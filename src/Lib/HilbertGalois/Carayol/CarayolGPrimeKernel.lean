module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
public import Lib.HilbertGalois.Carayol.CarayolGPrimePoincareSeries
import Lib.HilbertGalois.Carayol.CarayolGPrimeBasis
import Lib.HilbertGalois.Carayol.CarayolGPrimePoincareReprod
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TotallySplit

/-!
# Cocompact `G'` Poincaré–Bergman Kernel and Hilbert–Schmidt / Finite-Rank Trace Identity

Defines `gPrimePoincareKernelRight` and `gPrimePoincareKernel`, and proves
`gPrime_petersson_trace_eq_kernel_integral` for any `hT`-preserving Hecke linear
combination `gPrimeHeckeSum D τ₀ d w I a h` on `IndefGPrimeForms D τ₀ hsplit d w χ K`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimePoincareKernel

open Classical in
/-- Cocompact `G'` Poincaré–Bergman kernel for a single right translation `h`. -/
def gPrimePoincareKernelRight (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (h : carayolSimilAdelic D d) (z y : UpperHalfPlane) (g : carayolSimilAdelic D d)
    (c : G'CurveComponents D d K) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w where
  toFun v₀ := gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y (g * h)
  map_add' v₁ v₂ := by
    have h1 := gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
      χ hχ_cen hNeat c z y v₁ (g * h)
    have h2 := gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
      χ hχ_cen hNeat c z y v₂ (g * h)
    rw [gPrimePoincareSeries, gPrimePoincareSeries, gPrimePoincareSeries, ← h1.tsum_add h2]
    refine tsum_congr fun γ ↦ ?_
    split_ifs <;> simp [map_add]
  map_smul' r v₀ := by
    have h1 := gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
      χ hχ_cen hNeat c z y v₀ (g * h)
    rw [gPrimePoincareSeries, gPrimePoincareSeries, RingHom.id_apply,
      ← (h1.hasSum.const_smul r).tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    split_ifs <;> simp [map_smul]

/-- Cocompact `G'` Poincaré–Bergman kernel for `gPrimeHeckeSum D τ₀ d w I a h`. -/
def gPrimePoincareKernel (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (z y : UpperHalfPlane) (g : carayolSimilAdelic D d) (c : G'CurveComponents D d K) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  ∑ i ∈ I, a i • gPrimePoincareKernelRight D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
    χ hχ_cen hNeat (h i) z y g c

lemma gPrimePoincareKernel_apply_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (z y : UpperHalfPlane) (g : carayolSimilAdelic D d) (c : G'CurveComponents D d K)
    (v₀ : IndefWeightSpace F τ₀ w) :
    gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
        I a h z y g c v₀ =
      gPrimeHeckeSum D τ₀ d w I a h (gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀) y g := by
  rw [gPrimePoincareKernel, gPrimeHeckeSum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- **Cocompact `G'` Trace Formula** for `T = gPrimeHeckeSum D τ₀ d w I a h`
on `IndefGPrimeForms D τ₀ hsplit d w χ K` (`w.k τ₀ ≥ 3`). -/
theorem gPrime_petersson_trace_eq_kernel_integral (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hT : ∀ f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K,
      gPrimeHeckeSum D τ₀ d w I a h f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) :
    LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K)
        ((gPrimeHeckeSum D τ₀ d w I a h).restrict hT) =
      ∑ᶠ c : G'CurveComponents D d K,
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
              I a h z z c.out c) *
            (z.im : ℂ) ^ (w.k τ₀) := by
  classical
  have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
  let _ := Fintype.ofFinite (G'CurveComponents D d K)
  have hw₀ : 2 ≤ w.k τ₀ := by omega
  obtain ⟨n, b, _, hb_repr, hb_tr⟩ :=
    exists_gPrimePetersson_orthonormalBasis D τ₀ hF hindef hsplit 𝒪 hw₀ χ hKo hNeat
  let T := gPrimeHeckeSum D τ₀ d w I a h
  let T_sub : IndefGPrimeForms D τ₀ hsplit d w χ K →ₗ[ℂ] IndefGPrimeForms D τ₀ hsplit d w χ K :=
    T.restrict hT
  rw [hb_tr T_sub]
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let u₀ (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
  have htr_pt (c : G'CurveComponents D d K) (z : UpperHalfPlane) :
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
          (gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
            I a h z z c.out c) =
        ∑ k : Fin n, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ := by
    let A := gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
      I a h z z c.out c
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
      let P_α : IndefGPrimeForms D τ₀ hsplit d w χ K :=
        ⟨gPrimePoincareSeries D τ₀ hsplit w χ K c z (u₀ α),
         gPrimePoincareSeries_mem_indefGPrimeForms D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
           χ hχ_cen hNeat c z (u₀ α)⟩
      have hP_eval : A (u₀ α) = (T_sub P_α).1 z c.out :=
        gPrimePoincareKernel_apply_eq D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
          I a h z z c.out c (u₀ α)
      have hTP : (T_sub P_α).1 z c.out =
          ∑ k : Fin n, gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat (b k) P_α •
            (T_sub (b k)).1 z c.out := by
        have h1 := congrArg (fun g : IndefGPrimeForms D τ₀ hsplit d w χ K ↦ (T_sub g).1 z c.out)
          (hb_repr P_α)
        rw [map_sum] at h1
        simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply] at h1
        exact h1.symm
      have hcoeff (k : Fin n) :
          gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat (b k) P_α =
            ⟪e ((b k).1 z c.out), EuclideanSpace.basisFun ι₀ ℂ α⟫_ℂ := by
        have hsym := (gPrimePeterssonCore D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat).conj_inner_symm
          (b k) P_α
        change starRingEnd ℂ (gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat P_α (b k)) =
          gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat (b k) P_α at hsym
        rw [← hsym, gPrimePeterssonInner_poincareSeries D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
          χ hχ_cen hKo hNeat c z (u₀ α) (b k)]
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
  simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hint_k (k : Fin n) : IntegrableOn (fun z : UpperHalfPlane ↦
      ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
      (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) :=
    integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat (b k) (T_sub (b k)) c
  have hint_sum (s : Finset (Fin n)) : IntegrableOn (fun z : UpperHalfPlane ↦
        ∑ k ∈ s, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
        (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) ∧
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          ∑ k ∈ s, ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) =
        ∑ k ∈ s, ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          ⟪e ((b k).1 z c.out), e ((T_sub (b k)).1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_k a).add ih.1, (integral_add (hint_k a) ih.1).trans (by rw [ih.2])⟩
  rw [← (hint_sum Finset.univ).2]
  refine setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
    fun z _ ↦ ?_
  rw [htr_pt c z, Finset.sum_mul]

end GPrimePoincareKernel

end Lib.HilbertGalois.Carayol
