module

public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianDeriv
import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Modularity of the Ratio Wronskian (`WronskianSlash`)

If `f₀, f_1, …, f_g` are invariant under `slash k γ` for some `γ ∈ GL₂⁺(F)`, then the ratio
Wronskian `W = det (f₀ ∂_j f_k − f_k ∂_j f₀)` is invariant under `slash (2 g k + 2) γ`.

1. `hasDerivAt_num_div_denom`: `d/dz ((az+b)/(cz+d)) = (ad − bc)/(cz+d)²`.
2. `finMoebius`, `hasFDerivAt_finMoebius`: the Möbius action in the coordinates `Fin g → ℂ` and
   its (diagonal) derivative `finMoebiusDeriv`.
3. `wronskianEntry_smul`: `E_{kj}(τ) = j(γ,τ)² · γ'_j(τ) · E_{kj}(γτ)` for the Wronskian entries
   `E_{kj} = f₀ ∂_j f_k − f_k ∂_j f₀` (differentiate `f = j(γ, ·) · (f ∘ γ)`; no division).
4. `prod_automorphyFactor_sq_mul_finMoebiusDeriv`: `∏_j j_k(γ,τ)² γ'_j(τ) = j_{2gk+2}(γ,τ)`.
5. `slash_ratioWronskian`: the weight-`2 g k + 2` invariance of `W`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

/-- Derivative of a real Möbius transformation: `d/dz ((az+b)/(cz+d)) = (ad − bc)/(cz+d)²`. -/
theorem hasDerivAt_num_div_denom (g : GL (Fin 2) ℝ) {c : ℂ}
    (hc : UpperHalfPlane.denom g c ≠ 0) :
    HasDerivAt (fun y ↦ UpperHalfPlane.num g y / UpperHalfPlane.denom g y)
      (((g.det : ℝ) : ℂ) / UpperHalfPlane.denom g c ^ 2) c := by
  have hn : HasDerivAt (fun y : ℂ ↦ UpperHalfPlane.num g y) ((g 0 0 : ℝ) : ℂ) c := by
    have h := ((hasDerivAt_id' c).const_mul ((g 0 0 : ℝ) : ℂ)).add_const ((g 0 1 : ℝ) : ℂ)
    simpa [UpperHalfPlane.num] using h
  have hd : HasDerivAt (fun y : ℂ ↦ UpperHalfPlane.denom g y) ((g 1 0 : ℝ) : ℂ) c := by
    have h := ((hasDerivAt_id' c).const_mul ((g 1 0 : ℝ) : ℂ)).add_const ((g 1 1 : ℝ) : ℂ)
    simpa [UpperHalfPlane.denom] using h
  have h := hn.div hd hc
  have hdet : ((g.det : ℝ) : ℂ) = ((g 0 0 : ℝ) : ℂ) * UpperHalfPlane.denom g c -
      UpperHalfPlane.num g c * ((g 1 0 : ℝ) : ℂ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
    push_cast
    ring
  rw [hdet]
  exact h

/-- Abstract product rule: for `P = a p`, `Q = a q`, `P · DQ − Q · DP = a² (p · Dq − q · Dp)`. -/
theorem mul_fderiv_sub_mul_fderiv_of_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a p q : E → ℂ} {a' p' q' : E →L[ℂ] ℂ} {z : E} (ha : HasFDerivAt a a' z)
    (hp : HasFDerivAt p p' z) (hq : HasFDerivAt q q' z) (v : E) :
    a z * p z * fderiv ℂ (fun y ↦ a y * q y) z v - a z * q z * fderiv ℂ (fun y ↦ a y * p y) z v =
      a z ^ 2 * (p z * q' v - q z * p' v) := by
  have h1 : fderiv ℂ (fun y ↦ a y * q y) z = a z • q' + q z • a' := (ha.mul hq).fderiv
  have h2 : fderiv ℂ (fun y ↦ a y * p y) z = a z • p' + p z • a' := (ha.mul hp).fderiv
  rw [h1, h2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The Möbius action of `γ ∈ GL₂(F)` in the coordinates `Fin (card (InfinitePlace F)) → ℂ`. -/
def finMoebius (γ : GL (Fin 2) F) (z : Fin (Fintype.card (InfinitePlace F)) → ℂ) :
    Fin (Fintype.card (InfinitePlace F)) → ℂ :=
  fun j ↦ UpperHalfPlane.num (toGLReal ((Fintype.equivFin (InfinitePlace F)).symm j) γ) (z j) /
    UpperHalfPlane.denom (toGLReal ((Fintype.equivFin (InfinitePlace F)).symm j) γ) (z j)

/-- The derivative `det_j γ / (c_j τ_j + d_j)²` of the Möbius action of `γ` in coordinate `j`. -/
def finMoebiusDeriv (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F)
    (j : Fin (Fintype.card (InfinitePlace F))) : ℂ :=
  (((toGLReal ((Fintype.equivFin (InfinitePlace F)).symm j) γ).det : ℝ) : ℂ) /
    UpperHalfPlane.denom (toGLReal ((Fintype.equivFin (InfinitePlace F)).symm j) γ)
      (τ ((Fintype.equivFin (InfinitePlace F)).symm j)) ^ 2

theorem finMoebius_finOfHalfSpace {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) : finMoebius γ (finOfHalfSpace τ) = finOfHalfSpace (γ • τ) := by
  ext j
  simp only [finMoebius, finOfHalfSpace, Lib.HilbertModularForms.smul_apply]
  rw [UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ _)]

theorem halfSpaceOfFin_finMoebius {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {z : Fin (Fintype.card (InfinitePlace F)) → ℂ} (hz : z ∈ halfSpaceFinSet F) :
    halfSpaceOfFin (finMoebius γ z) = γ • halfSpaceOfFin z := by
  have h := finMoebius_finOfHalfSpace hγ (halfSpaceOfFin z)
  rw [finOfHalfSpace_halfSpaceOfFin hz] at h
  rw [h, halfSpaceOfFin_finOfHalfSpace]

/-- The (diagonal) derivative of `finMoebius γ` at `τ` as a continuous linear map. -/
def finMoebiusFDeriv (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (Fin (Fintype.card (InfinitePlace F)) → ℂ) →L[ℂ]
      (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ finMoebiusDeriv γ τ j •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (Fintype.card (InfinitePlace F)) ↦ ℂ) j

theorem finMoebiusFDeriv_single (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F)
    (j : Fin (Fintype.card (InfinitePlace F))) :
    finMoebiusFDeriv γ τ (Pi.single j 1) = finMoebiusDeriv γ τ j •
      (Pi.single j (1 : ℂ) : Fin (Fintype.card (InfinitePlace F)) → ℂ) := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [finMoebiusFDeriv]
  · simp [finMoebiusFDeriv, hij]

theorem hasFDerivAt_finMoebius (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    HasFDerivAt (finMoebius γ) (finMoebiusFDeriv γ τ) (finOfHalfSpace τ) := by
  unfold finMoebiusFDeriv
  refine (hasFDerivAt_pi (φ := fun j z ↦ finMoebius γ z j)).mpr fun j ↦ ?_
  have h := hasDerivAt_num_div_denom
    (toGLReal ((Fintype.equivFin (InfinitePlace F)).symm j) γ) (c := finOfHalfSpace τ j)
    (UpperHalfPlane.denom_ne_zero _ (τ ((Fintype.equivFin (InfinitePlace F)).symm j)))
  have hp : HasFDerivAt (fun z : Fin (Fintype.card (InfinitePlace F)) → ℂ ↦ z j)
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (Fintype.card (InfinitePlace F)) ↦ ℂ) j) (finOfHalfSpace τ) :=
    hasFDerivAt_apply j _
  exact HasDerivAt.comp_hasFDerivAt (finOfHalfSpace τ) h hp

theorem differentiableAt_automorphyFactor_fin (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {z : Fin (Fintype.card (InfinitePlace F)) → ℂ} (hz : z ∈ halfSpaceFinSet F) :
    DifferentiableAt ℂ (fun y ↦ automorphyFactor k γ (halfSpaceOfFin y)) z := by
  let A : HolomorphicHalfSpaceRing F :=
    ⟨slash k γ (fun _ ↦ 1), (isHolomorphic_const 1).slash k hγ⟩
  have h := (analyticAt_comp_halfSpaceOfFin A hz).differentiableAt
  have heq : (fun y ↦ A.1 (halfSpaceOfFin y)) =
      fun y ↦ automorphyFactor k γ (halfSpaceOfFin y) := funext fun y ↦ mul_one _
  rwa [heq] at h

/-- **Transformation of the Wronskian entries:** for `f₀, f` invariant under `slash k γ`,
`E(τ) = j_k(γ,τ)² · γ'_j(τ) · E(γτ)` where `E = f₀ ∂_j f − f ∂_j f₀`. -/
theorem wronskianEntry_smul (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {f₀ f : HolomorphicHalfSpaceRing F} (hf₀ : slash k γ f₀.1 = f₀.1)
    (hf : slash k γ f.1 = f.1) (τ : HilbertHalfSpace F)
    (j : Fin (Fintype.card (InfinitePlace F))) :
    f₀.1 τ * finPartialFun j f τ - f.1 τ * finPartialFun j f₀ τ =
      automorphyFactor k γ τ ^ 2 * finMoebiusDeriv γ τ j *
        (f₀.1 (γ • τ) * finPartialFun j f (γ • τ) - f.1 (γ • τ) * finPartialFun j f₀ (γ • τ)) := by
  have hz₀ : finOfHalfSpace τ ∈ halfSpaceFinSet F := finOfHalfSpace_mem τ
  have hτ : halfSpaceOfFin (finOfHalfSpace τ) = τ := halfSpaceOfFin_finOfHalfSpace τ
  have hMz : finMoebius γ (finOfHalfSpace τ) = finOfHalfSpace (γ • τ) :=
    finMoebius_finOfHalfSpace hγ τ
  let a : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → ℂ :=
    fun y ↦ automorphyFactor k γ (halfSpaceOfFin y)
  have ha : HasFDerivAt a (fderiv ℂ a (finOfHalfSpace τ)) (finOfHalfSpace τ) :=
    (differentiableAt_automorphyFactor_fin k hγ hz₀).hasFDerivAt
  have haz : a (finOfHalfSpace τ) = automorphyFactor k γ τ := by simp only [a, hτ]
  have hpz (h : HolomorphicHalfSpaceRing F) :
      h.1 (halfSpaceOfFin (finMoebius γ (finOfHalfSpace τ))) = h.1 (γ • τ) := by
    rw [hMz, halfSpaceOfFin_finOfHalfSpace]
  have key (h : HolomorphicHalfSpaceRing F) (hh : slash k γ h.1 = h.1) :
      h.1 τ = a (finOfHalfSpace τ) * h.1 (γ • τ) ∧
      fderiv ℂ (fun y ↦ h.1 (halfSpaceOfFin y)) (finOfHalfSpace τ) =
        fderiv ℂ (fun y ↦ a y * h.1 (halfSpaceOfFin (finMoebius γ y))) (finOfHalfSpace τ) ∧
      HasFDerivAt (fun y ↦ h.1 (halfSpaceOfFin (finMoebius γ y)))
        ((fderiv ℂ (fun y ↦ h.1 (halfSpaceOfFin y)) (finOfHalfSpace (γ • τ))).comp
          (finMoebiusFDeriv γ τ)) (finOfHalfSpace τ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [haz]
      exact (congrFun hh τ).symm
    · refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_halfSpaceFinSet.mem_nhds hz₀] with y hy
      rw [halfSpaceOfFin_finMoebius hγ hy]
      exact (congrFun hh (halfSpaceOfFin y)).symm
    · have hd : HasFDerivAt (fun y ↦ h.1 (halfSpaceOfFin y))
          (fderiv ℂ (fun y ↦ h.1 (halfSpaceOfFin y)) (finOfHalfSpace (γ • τ)))
          (finMoebius γ (finOfHalfSpace τ)) := by
        rw [hMz]
        exact (analyticAt_comp_halfSpaceOfFin h
          (finOfHalfSpace_mem _)).differentiableAt.hasFDerivAt
      exact hd.comp (finOfHalfSpace τ) (hasFDerivAt_finMoebius γ τ)
  obtain ⟨h₀v, h₀d, h₀c⟩ := key f₀ hf₀
  obtain ⟨hv, hd, hc⟩ := key f hf
  have hpart (h : HolomorphicHalfSpaceRing F) :
      ((fderiv ℂ (fun y ↦ h.1 (halfSpaceOfFin y)) (finOfHalfSpace (γ • τ))).comp
        (finMoebiusFDeriv γ τ)) (Pi.single j 1) =
        finMoebiusDeriv γ τ j * finPartialFun j h (γ • τ) := by
    rw [ContinuousLinearMap.comp_apply, finMoebiusFDeriv_single, map_smul, smul_eq_mul]
    rfl
  have main := mul_fderiv_sub_mul_fderiv_of_mul ha h₀c hc (Pi.single j 1)
  simp only [hpz, hpart] at main
  change f₀.1 τ * fderiv ℂ (fun y ↦ f.1 (halfSpaceOfFin y)) (finOfHalfSpace τ) (Pi.single j 1) -
    f.1 τ * fderiv ℂ (fun y ↦ f₀.1 (halfSpaceOfFin y)) (finOfHalfSpace τ) (Pi.single j 1) = _
  rw [hd, h₀d, h₀v, hv, main, haz]
  ring

/-- The Wronskian at `τ` is the Wronskian at `γ τ` times `∏_j j_k(γ,τ)² γ'_j(τ)`. -/
theorem ratioWronskian_smul (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf₀ : slash k γ f₀.1 = f₀.1) (hf : ∀ i, slash k γ (f_basis i).1 = (f_basis i).1)
    (τ : HilbertHalfSpace F) :
    (ratioWronskian f₀ f_basis).1 τ =
      (∏ j, automorphyFactor k γ τ ^ 2 * finMoebiusDeriv γ τ j) *
        (ratioWronskian f₀ f_basis).1 (γ • τ) := by
  rw [ratioWronskian_apply, ratioWronskian_apply,
    ← Matrix.det_mul_row (fun j ↦ automorphyFactor k γ τ ^ 2 * finMoebiusDeriv γ τ j)]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact wronskianEntry_smul k hγ hf₀ (hf i) τ j

private theorem prod_toGLReal_det_eq_norm (γ : GL (Fin 2) F) :
    ∏ w : InfinitePlace F, ((toGLReal w γ).det : ℝ) = (Algebra.norm ℚ (γ.det : F) : ℝ) := by
  have hdet (w : InfinitePlace F) : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
    change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
      realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
    rw [RingHom.map_det]
  simp_rw [hdet]
  have h : ((∏ w : InfinitePlace F, realEmb w (γ.det : F) : ℝ) : ℂ) =
      ((Algebra.norm ℚ (γ.det : F) : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (γ.det : F)),
      Algebra.norm_eq_prod_embeddings ℚ ℂ (γ.det : F),
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (γ.det : F))
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ (γ.det : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

/-- **Automorphy factor matching:** `∏_j j_k(γ,τ)² γ'_j(τ) = j_{2gk+2}(γ,τ)` for `γ ∈ GL₂⁺(F)`. -/
theorem prod_automorphyFactor_sq_mul_finMoebiusDeriv (k : ℤ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∏ j, automorphyFactor k γ τ ^ 2 * finMoebiusDeriv γ τ j =
      automorphyFactor (2 * (Fintype.card (InfinitePlace F) : ℤ) * k + 2) γ τ := by
  set D : ℂ := ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) with hD_def
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ UpperHalfPlane.denom_ne_zero _ _
  set N : ℝ := (Algebra.norm ℚ (γ.det : F) : ℝ) with hN_def
  have hNprod : ∏ w : InfinitePlace F, ((toGLReal w γ).det : ℝ) = N :=
    prod_toGLReal_det_eq_norm γ
  have hN : 0 < N := hNprod ▸ Finset.prod_pos fun w _ ↦ toGLReal_det_pos hγ w
  have hauto (m : ℤ) : automorphyFactor m γ τ = ((N ^ ((m : ℝ) / 2) : ℝ) : ℂ) * D ^ (-m) := by
    rw [automorphyFactor, detNormFactor, Finset.prod_zpow, abs_of_pos hN]
  have hprod : ∏ j, finMoebiusDeriv γ τ j = (N : ℂ) / D ^ 2 := by
    have h := Equiv.prod_comp (Fintype.equivFin (InfinitePlace F)).symm (fun w ↦
      (((toGLReal w γ).det : ℝ) : ℂ) / UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ 2)
    rw [show ∏ j, finMoebiusDeriv γ τ j = _ from h, Finset.prod_div_distrib, Finset.prod_pow,
      ← Complex.ofReal_prod, hNprod]
  have hNpow : N ^ (((2 * (Fintype.card (InfinitePlace F) : ℤ) * k + 2 : ℤ) : ℝ) / 2) =
      ((N ^ ((k : ℝ) / 2)) ^ 2) ^ Fintype.card (InfinitePlace F) * N := by
    calc N ^ (((2 * (Fintype.card (InfinitePlace F) : ℤ) * k + 2 : ℤ) : ℝ) / 2)
        = N ^ ((k : ℝ) / 2 * ((2 * Fintype.card (InfinitePlace F) : ℕ) : ℝ) + 1) := by
          congr 1; push_cast; ring
      _ = (N ^ ((k : ℝ) / 2)) ^ (2 * Fintype.card (InfinitePlace F)) * N := by
          rw [Real.rpow_add hN, Real.rpow_one, Real.rpow_mul hN.le, Real.rpow_natCast]
      _ = _ := by rw [pow_mul]
  have hDpow : D ^ (-(2 * (Fintype.card (InfinitePlace F) : ℤ) * k + 2)) =
      ((D ^ (-k)) ^ 2) ^ Fintype.card (InfinitePlace F) / D ^ 2 := by
    rw [← pow_mul, ← zpow_natCast (D ^ (-k)), ← zpow_mul, div_eq_mul_inv, ← zpow_natCast D 2,
      ← zpow_neg, ← zpow_add₀ hD]
    congr 1; push_cast; ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod,
    hauto, hauto, hNpow, hDpow]
  push_cast
  ring

/-- **Modularity of the ratio Wronskian:** if `f₀` and all `f_basis i` are invariant under
`slash k γ` for some `γ ∈ GL₂⁺(F)`, then `ratioWronskian f₀ f_basis` is invariant under
`slash (2 g k + 2) γ`, `g = [F : ℚ]`. -/
theorem slash_ratioWronskian (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf₀ : slash k γ f₀.1 = f₀.1) (hf : ∀ i, slash k γ (f_basis i).1 = (f_basis i).1) :
    slash (2 * (Fintype.card (InfinitePlace F) : ℤ) * k + 2) γ (ratioWronskian f₀ f_basis).1 =
      (ratioWronskian f₀ f_basis).1 := by
  funext τ
  change automorphyFactor _ γ τ * (ratioWronskian f₀ f_basis).1 (γ • τ) = _
  rw [← prod_automorphyFactor_sq_mul_finMoebiusDeriv k hγ τ, ← ratioWronskian_smul k hγ hf₀ hf τ]

end Lib.HilbertModularForms.Silliman.Rationality
