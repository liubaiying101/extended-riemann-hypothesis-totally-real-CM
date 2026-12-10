module

public import Lib.HilbertGalois.Carayol.CarayolRealSplitting

/-!
# Upper-half-plane complex structure `J_z` of signature `(1,1)` at `τ₀` and `(0,2)` at `τ ≠ τ₀`

Defines the `GL₂⁺(ℝ)`-equivariant complex structure matrix
`j(z) = (1 / Im z) !![Re z, -|z|²; 1, -Re z]` on `ℝ²` (`j(z)² = -1`, `det j(z) = 1`,
`g · j(z) · g⁻¹ = j(g • z)`), its associated positive-definite symmetric form
`P(z) = -J₀⁻¹ j(z)ᵀ`, and the `B`-commuting complex structure `carayolJ z` on
`carayolComplexMatrix F`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix
open scoped Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

/-- Standard `GL₂⁺(ℝ)`-equivariant complex structure `j(z) ∈ SL₂(ℝ)` with `j(z)² = -I₂` and
`j(z) [z; 1] = i [z; 1]`. -/
def uhpComplexMatrix (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re / z.im, -(z.re ^ 2 + z.im ^ 2) / z.im; 1 / z.im, -z.re / z.im]

/-- Positive-definite symmetric real matrix `P(z) = -J₀⁻¹ j(z)ᵀ = (1/y) !![x²+y², x; x, 1]`. -/
def uhpPosSymMatrix (z : UpperHalfPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z.re ^ 2 + z.im ^ 2) / z.im, z.re / z.im; z.re / z.im, 1 / z.im]

/-- Complex structure `J_z` on `carayolComplexMatrix F`: right multiplication by `-sgn τ₀ · j(z)`
at `τ₀` and scalar multiplication by `sgn τ · i` at every `τ ≠ τ₀`. -/
def carayolJ {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (z : UpperHalfPlane) :
    carayolComplexMatrix F →ₗ[ℝ] carayolComplexMatrix F where
  toFun X τ := open scoped Classical in
    if τ = τ₀ then X τ * (-(sgn τ₀ : ℂ) • (uhpComplexMatrix z).map (algebraMap ℝ ℂ))
    else ((sgn τ : ℂ) * Complex.I) • X τ
  map_add' X Y := by
    ext τ i j
    open scoped Classical in
    by_cases h : τ = τ₀ <;> simp [h, add_mul, smul_add] <;> ring
  map_smul' r X := by
    ext τ i j
    open scoped Classical in
    by_cases h : τ = τ₀
    · simp only [h, ↓reduceIte, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc]
    · simp only [h, ↓reduceIte, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
        Complex.real_smul]
      ring

section UhpComplexStructProperties

/-- `j(z)² = -I₂` for every `z ∈ ℍ`. -/
theorem uhpComplexMatrix_sq (z : UpperHalfPlane) :
    uhpComplexMatrix z * uhpComplexMatrix z = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uhpComplexMatrix] <;>
    field_simp [z.im_ne_zero] <;>
    ring

/-- `det(j(z)) = 1` for every `z ∈ ℍ`. -/
theorem uhpComplexMatrix_det (z : UpperHalfPlane) :
    (uhpComplexMatrix z).det = 1 := by
  simp only [uhpComplexMatrix, det_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, empty_val', cons_val_one]
  field_simp [z.im_ne_zero]
  ring

/-- `GL₂⁺(ℝ)`-equivariance: `g · j(z) · g⁻¹ = j(g • z)` for every `g ∈ GL₂(ℝ)` with `det g > 0`. -/
theorem uhpComplexMatrix_conj_eq (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (z : UpperHalfPlane) :
    g.val * uhpComplexMatrix z * (g⁻¹ : GL (Fin 2) ℝ).val = uhpComplexMatrix (g • z) := by
  have hmul : g.val * uhpComplexMatrix z = uhpComplexMatrix (g • z) * g.val := by
    have hsmul : ((g • z : UpperHalfPlane) : ℂ) =
        UpperHalfPlane.num g z / UpperHalfPlane.denom g z :=
      UpperHalfPlane.coe_smul_of_det_pos hg z
    have hD : Complex.normSq (UpperHalfPlane.denom g z) ≠ 0 :=
      UpperHalfPlane.normSq_denom_ne_zero g z.im_ne_zero
    have him : (g • z).im = g.det.val * z.im / Complex.normSq (UpperHalfPlane.denom g z) := by
      rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
    have hre : (g • z).re = (UpperHalfPlane.num g z / UpperHalfPlane.denom g z).re :=
      UpperHalfPlane.re_smul g z
    have hsq : (g • z).re ^ 2 + (g • z).im ^ 2 =
        Complex.normSq (UpperHalfPlane.num g z) / Complex.normSq (UpperHalfPlane.denom g z) := by
      have h1 : (g • z).re ^ 2 + (g • z).im ^ 2 =
          Complex.normSq ((g • z : UpperHalfPlane) : ℂ) := by
        simp [Complex.normSq_apply, sq]
      rw [h1, hsmul, map_div₀]
    have hdet : g.det.val ≠ 0 := hg.ne'
    have hdet2 : g.val.det ≠ 0 := by simpa using hdet
    have hdet_eq2 : g.val.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := det_fin_two _
    have hnormNum : Complex.normSq (UpperHalfPlane.num g z) =
        (g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2 := by
      simp [UpperHalfPlane.num, Complex.normSq_apply, sq]
    have hnormDen : Complex.normSq (UpperHalfPlane.denom g z) =
        (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
      simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]
    have hre' : (g • z).re =
        ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
          Complex.normSq (UpperHalfPlane.denom g z) := by
      rw [hre, Complex.div_re]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
      ring
    have h00 : (uhpComplexMatrix (g • z)) 0 0 =
        ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
          (g.det.val * z.im) := by
      simp only [uhpComplexMatrix, of_apply, cons_val_zero]
      rw [hre', him]
      field_simp [z.im_ne_zero, hdet, hD]
    have h01 : (uhpComplexMatrix (g • z)) 0 1 =
        -((g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2) / (g.det.val * z.im) := by
      simp only [uhpComplexMatrix, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      rw [hsq, him, hnormNum]
      field_simp [z.im_ne_zero, hdet, hD]
    have h10 : (uhpComplexMatrix (g • z)) 1 0 =
        ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) / (g.det.val * z.im) := by
      simp only [uhpComplexMatrix, of_apply, cons_val_one, cons_val_zero]
      rw [him, hnormDen]
      field_simp [z.im_ne_zero, hdet, hD]
    have h11 : (uhpComplexMatrix (g • z)) 1 1 =
        -((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
          (g.det.val * z.im) := by
      simp only [uhpComplexMatrix, of_apply, cons_val_one, cons_val_fin_one]
      rw [hre', him]
      field_simp [z.im_ne_zero, hdet, hD]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp only [h00, h01, h10, h11] <;>
      simp [uhpComplexMatrix] <;>
      field_simp [z.im_ne_zero, hdet, hdet2] <;>
      rw [hdet_eq2] <;>
      ring
  rw [hmul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Exact symplectic identity `(-J₀) * j(z)ᵀ = -P(z)` (note `J₀⁻¹ = -J₀`). -/
theorem uhpSymp_mul_transpose (z : UpperHalfPlane) :
    (-sympJ0) * (uhpComplexMatrix z)ᵀ = -uhpPosSymMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sympJ0, uhpComplexMatrix, uhpPosSymMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Symplectic invariance `j(z) * (-J₀) * j(z)ᵀ = -J₀`. -/
theorem uhpSymp_invariant (z : UpperHalfPlane) :
    uhpComplexMatrix z * (-sympJ0) * (uhpComplexMatrix z)ᵀ = -sympJ0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uhpComplexMatrix, sympJ0, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [z.im_ne_zero] <;>
    ring

/-- `uhpPosSymMatrix z` is Hermitian (symmetric) and strictly positive definite on `ℂ²` and `ℝ²`. -/
theorem uhpPosSymMatrix_posDef (z : UpperHalfPlane) :
    ((uhpPosSymMatrix z).map (algebraMap ℝ ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uhpPosSymMatrix, conjTranspose_apply]
  · rw [Complex.pos_iff]
    have hy : 0 < z.im := z.im_pos
    have hy0 : z.im ≠ 0 := z.im_ne_zero
    have hre : (star v ⬝ᵥ (((uhpPosSymMatrix z).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        ((z.re * (v 0).re + (v 1).re) ^ 2 + (z.re * (v 0).im + (v 1).im) ^ 2) / z.im +
          z.im * ((v 0).re ^ 2 + (v 0).im ^ 2) := by
      simp only [uhpPosSymMatrix, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
        map_apply, Complex.coe_algebraMap, Pi.star_apply, Complex.star_def,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, empty_val', cons_val_one,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hy0]
      ring
    have him : 0 = (star v ⬝ᵥ (((uhpPosSymMatrix z).map (algebraMap ℝ ℂ)) *ᵥ v)).im := by
      simp only [uhpPosSymMatrix, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue,
        map_apply, Complex.coe_algebraMap, Pi.star_apply, Complex.star_def,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, empty_val', cons_val_one,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine ⟨?_, him⟩
    rw [hre]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
      have hv1sq : 0 < (v 1).re ^ 2 + (v 1).im ^ 2 := by
        rcases not_and_or.mp (Complex.ext_iff.not.mp hv1) with h | h <;>
          simp only [Complex.zero_re, Complex.zero_im] at h <;> positivity
      simp only [hv0, Complex.zero_re, Complex.zero_im, mul_zero, zero_add, sq, add_zero]
      exact div_pos (by simpa [sq] using hv1sq) hy
    · have hv0sq : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
        rcases not_and_or.mp (Complex.ext_iff.not.mp hv0) with h | h <;>
          simp only [Complex.zero_re, Complex.zero_im] at h <;> positivity
      have h1 : 0 ≤ ((z.re * (v 0).re + (v 1).re) ^ 2 +
          (z.re * (v 0).im + (v 1).im) ^ 2) / z.im := by positivity
      linarith [mul_pos hy hv0sq]

/-- `carayolJ τ₀ sgn z` squares to `-id` and commutes with componentwise left matrix
multiplication (hence with left multiplication by `B = D ⊗_F E_d`). -/
theorem carayolJ_sq_and_left_mul {F : Type} [Field F] [NumberField F] (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (z : UpperHalfPlane) (X M : carayolComplexMatrix F) :
    carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X) = -X ∧
    carayolJ τ₀ sgn z (fun τ ↦ M τ * X τ) = (fun τ ↦ M τ * carayolJ τ₀ sgn z X τ) := by
  refine ⟨?_, ?_⟩
  · ext τ i j
    open scoped Classical in
    by_cases h : τ = τ₀
    · have hs : sgn τ₀ ^ 2 = 1 := by rcases hsgn τ₀ with h1 | h1 <;> simp [h1]
      have hJsq : (uhpComplexMatrix z).map (algebraMap ℝ ℂ) *
          (uhpComplexMatrix z).map (algebraMap ℝ ℂ) = -1 := by
        rw [← Matrix.map_mul, uhpComplexMatrix_sq]
        ext a b; fin_cases a <;> fin_cases b <;> simp
      have hsc : (-(sgn τ₀ : ℂ)) * (-(sgn τ₀ : ℂ)) = 1 := by
        calc (-(sgn τ₀ : ℂ)) * (-(sgn τ₀ : ℂ)) = ((sgn τ₀ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = 1 := by rw [hs]; norm_num
      have hstep : (X τ * (-(sgn τ₀ : ℂ) • (uhpComplexMatrix z).map (algebraMap ℝ ℂ))) *
          (-(sgn τ₀ : ℂ) • (uhpComplexMatrix z).map (algebraMap ℝ ℂ)) = -X τ := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, hJsq, hsc, one_smul,
          mul_neg, mul_one]
      simpa [carayolJ, h] using congrFun (congrFun hstep i) j
    · have hs : sgn τ ^ 2 = 1 := by rcases hsgn τ with h1 | h1 <;> simp [h1]
      have hsc : ((sgn τ : ℂ) * Complex.I) * ((sgn τ : ℂ) * Complex.I) = -1 := by
        calc ((sgn τ : ℂ) * Complex.I) * ((sgn τ : ℂ) * Complex.I)
            = ((sgn τ ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by push_cast; ring
          _ = -1 := by rw [hs, Complex.I_sq]; norm_num
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte, Pi.neg_apply,
        smul_smul, hsc, neg_smul, one_smul]
  · funext τ
    open scoped Classical in
    by_cases h : τ = τ₀
    · simp [carayolJ, h, mul_assoc]
    · simp [carayolJ, h]

end UhpComplexStructProperties

end Lib.HilbertGalois.Carayol
