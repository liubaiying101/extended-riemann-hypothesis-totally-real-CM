module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Silliman.Theta.E8Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Real `E_8` Euclidean space and canonical embedding

Defines `E8Real F := EuclideanSpace ℝ (InfinitePlace F × Fin 8)`, the equivalence
`realMixedEquiv` with `mixedSpace F` for totally real `F`, the invertible integer Gram matrix
`G_E8_GL`, and the `A_E8` continuous linear automorphism `AE8_CLE` with `det = 1`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding
open scoped Matrix nonZeroDivisors NumberField RealInnerProductSpace

namespace Lib.HilbertModularForms.Silliman.Theta

variable {F : Type} [Field F] [NumberField F]

/-- Euclidean space `ℝ^{InfinitePlace F × Fin 8}` carrying the global `E_8` lattice. -/
abbrev E8Real (F : Type) [Field F] [NumberField F] :=
  EuclideanSpace ℝ (InfinitePlace F × Fin 8)

lemma piLp_sum_apply {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℝ ι) (p : ι) :
    (∑ k ∈ s, f k) p = ∑ k ∈ s, f k p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-! ### Identification of `EuclideanSpace ℝ (InfinitePlace F)` with `mixedSpace F` -/

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Equivalence between `EuclideanSpace ℝ (InfinitePlace F)` and `mixedSpace F` for totally real `F`. -/
def realMixedEquiv :
    EuclideanSpace ℝ (InfinitePlace F) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F where
  toFun x := (fun w ↦ x w.1, fun w ↦ False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1)))
  invFun y := WithLp.toLp 2 fun w ↦ y.1 ⟨w, IsTotallyReal.isReal w⟩
  map_add' x y := by
    ext w
    · rfl
    · exact False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))
  map_smul' c x := by
    ext w
    · rfl
    · exact False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))
  left_inv x := by ext w; rfl
  right_inv y := by
    ext w
    · rfl
    · exact False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w ↦ ?_) (continuous_pi fun w ↦ ?_)
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) w.1).comp continuous_id
    · exact False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w ↦ ?_)
    exact (continuous_apply (⟨w, IsTotallyReal.isReal w⟩ : {w : InfinitePlace F // IsReal w})).comp
      continuous_fst

theorem realMixedEquiv_inner (x y : EuclideanSpace ℝ (InfinitePlace F)) :
    mixedInner F (realMixedEquiv x) (realMixedEquiv y) = ⟪x, y⟫ := by
  classical
  rw [mixedInner_def, PiLp.inner_apply]
  have h0 : ∑ w : {w : InfinitePlace F // IsComplex w},
      ((realMixedEquiv x).2 w * (starRingEnd ℂ) ((realMixedEquiv y).2 w)).re = 0 :=
    Finset.sum_eq_zero fun w _ ↦
      False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))
  rw [h0, add_zero]
  let e : InfinitePlace F ≃ {w : InfinitePlace F // IsReal w} :=
    ⟨fun w ↦ ⟨w, IsTotallyReal.isReal w⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [realMixedEquiv, e, RCLike.inner_apply, mul_comm]

omit [NumberField F] in
theorem realMixedEquiv_sigma (a : F) :
    realMixedEquiv (WithLp.toLp 2 fun w : InfinitePlace F ↦ realEmb w a) = mixedEmbedding F a := by
  ext w
  · rfl
  · exact False.elim (not_isReal_iff_isComplex.mpr w.2 (IsTotallyReal.isReal w.1))

end TotallyReal

/-! ### `G_E8` unit, `sigma8`, and `AE8_CLE` -/

/-- `G_E8` as an element of `GL (Fin 8) ℤ` (since `G_E8.det = 1`). -/
def G_E8_GL : GL (Fin 8) ℤ :=
  have hu : IsUnit G_E8.det := by rw [G_E8_det]; exact isUnit_one
  ⟨G_E8, G_E8⁻¹, Matrix.mul_nonsing_inv G_E8 hu, Matrix.nonsing_inv_mul G_E8 hu⟩

theorem G_E8_GL_val : (G_E8_GL : Matrix (Fin 8) (Fin 8) ℤ) = G_E8 := rfl

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Raw canonical embedding `(Fin 8 → F) → E8Real F` (before `A_E8`). -/
def sigma8 (x : Fin 8 → F) : E8Real F :=
  WithLp.toLp 2 fun p : InfinitePlace F × Fin 8 ↦ realEmb p.1 (x p.2)

@[simp]
theorem sigma8_apply (x : Fin 8 → F) (p : InfinitePlace F × Fin 8) :
    sigma8 x p = realEmb p.1 (x p.2) := rfl

theorem sigma8_add (x y : Fin 8 → F) : sigma8 (x + y) = sigma8 x + sigma8 y := by
  ext p; simp [sigma8, map_add]

theorem sigma8_neg (x : Fin 8 → F) : sigma8 (-x) = -sigma8 x := by
  ext p; simp [sigma8, map_neg]

end TotallyReal

/-- Block-diagonal continuous linear automorphism of `E8Real F` applying `A_E8` at each place. -/
def AE8_CLE : E8Real F ≃L[ℝ] E8Real F :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ ∑ i : Fin 8, A_E8 p.2 i * u (p.1, i)
      invFun := fun u ↦ WithLp.toLp 2 fun p ↦ ∑ i : Fin 8, A_E8⁻¹ p.2 i * u (p.1, i)
      map_add' := fun u v ↦ by
        ext p; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      left_inv := fun u ↦ by
        have hu : IsUnit A_E8.det := by rw [A_E8_det]; exact isUnit_one
        ext p
        change ∑ i : Fin 8, A_E8⁻¹ p.2 i * ∑ j : Fin 8, A_E8 i j * u (p.1, j) = u p
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hmul (j : Fin 8) : ∑ i : Fin 8, A_E8⁻¹ p.2 i * A_E8 i j =
            if p.2 = j then 1 else 0 := by
          have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A_E8 hu) p.2) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
        simp_rw [← Finset.sum_mul, hmul]
        simp
      right_inv := fun u ↦ by
        have hu : IsUnit A_E8.det := by rw [A_E8_det]; exact isUnit_one
        ext p
        change ∑ i : Fin 8, A_E8 p.2 i * ∑ j : Fin 8, A_E8⁻¹ i j * u (p.1, j) = u p
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hmul (j : Fin 8) : ∑ i : Fin 8, A_E8 p.2 i * A_E8⁻¹ i j =
            if p.2 = j then 1 else 0 := by
          have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A_E8 hu) p.2) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
        simp_rw [← Finset.sum_mul, hmul]
        simp }

theorem AE8_CLE_apply (u : E8Real F) (p : InfinitePlace F × Fin 8) :
    (AE8_CLE (F := F) u) p = ∑ i : Fin 8, A_E8 p.2 i * u (p.1, i) := rfl

theorem AE8_CLE_det : (AE8_CLE (F := F)).toLinearMap.det = 1 := by
  classical
  let o := EuclideanSpace.basisFun (InfinitePlace F × Fin 8) ℝ
  let M0 : Matrix (Fin 8 × InfinitePlace F) (Fin 8 × InfinitePlace F) ℝ :=
    Matrix.blockDiagonal (fun _ : InfinitePlace F ↦ A_E8)
  let M : Matrix (InfinitePlace F × Fin 8) (InfinitePlace F × Fin 8) ℝ :=
    M0.submatrix Prod.swap Prod.swap
  have hmat : LinearMap.toMatrix o.toBasis o.toBasis (AE8_CLE (F := F)).toLinearMap = M := by
    ext ⟨w₁, j₁⟩ ⟨w₂, j₂⟩
    rw [LinearMap.toMatrix_apply]
    change (AE8_CLE (F := F) (o (w₂, j₂))) (w₁, j₁) = M (w₁, j₁) (w₂, j₂)
    rw [AE8_CLE_apply]
    have ho (p : InfinitePlace F × Fin 8) :
        (o (w₂, j₂)) p = if p.1 = w₂ ∧ p.2 = j₂ then 1 else 0 := by
      simp [o, EuclideanSpace.basisFun_apply, Prod.ext_iff, eq_comm]
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [M, M0, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
        ↓reduceIte]
      rw [Finset.sum_eq_single j₂
        (fun i _ hi ↦ by simp [ho (w₁, i), hi])
        (fun h ↦ absurd (Finset.mem_univ j₂) h)]
      simp [ho (w₁, j₂)]
    · simp only [M, M0, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [ho (w₁, i), hw]
  rw [← LinearMap.det_toMatrix o.toBasis, hmat]
  change (M0.reindex (Equiv.prodComm (Fin 8) (InfinitePlace F))
    (Equiv.prodComm (Fin 8) (InfinitePlace F))).det = 1
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  exact Finset.prod_eq_one fun _ _ ↦ A_E8_det

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- `E_8` Euclidean embedding `toE8 x = AE8_CLE (sigma8 x)` for `x : Fin 8 → F`. -/
def toE8 (x : Fin 8 → F) : E8Real F := AE8_CLE (sigma8 x)

theorem toE8_add (x y : Fin 8 → F) : toE8 (x + y) = toE8 x + toE8 y := by
  rw [toE8, sigma8_add, map_add]; rfl

theorem toE8_neg (x : Fin 8 → F) : toE8 (-x) = -toE8 x := by
  rw [toE8, sigma8_neg, map_neg]; rfl

theorem inner_toE8 (x y : Fin 8 → F) :
    ⟪toE8 x, toE8 y⟫ = (Algebra.trace ℚ F (B_E8 x y) : ℝ) := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have htr (a : F) : (Algebra.trace ℚ F a : ℝ) = ∑ w : InfinitePlace F, realEmb w a := by
    have hC : ((Algebra.trace ℚ F a : ℚ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w a : ℝ) : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F a),
        _root_.trace_eq_sum_embeddings (L := F) ℂ (x := a),
        ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ a)
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ a) (fun _ ↦ rfl),
        ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ a),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
        rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
      have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by
        simp [InfinitePlace.mk_embedding]
      rw [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hmem, fun z hz ↦ Finset.card_le_one.mp hcard.le z hz _ hmem⟩,
        Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
      rfl
    exact_mod_cast hC
  rw [htr]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw := B_E8_real_eq_dot_A_E8 (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (y i))
  have hB : realEmb w (B_E8 x y) = B_E8 (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (y i)) := by
    simp only [B_E8, map_sum, map_mul, map_intCast]
  rw [hB, hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toE8, AE8_CLE_apply, sigma8_apply,
    Matrix.mulVec_apply, dotProduct, Matrix.row_apply, mul_comm]

theorem norm_sq_toE8 (x : Fin 8 → F) :
    ‖toE8 x‖ ^ 2 = 2 * ∑ w : InfinitePlace F, realEmb w (Q_E8 x) := by
  rw [← real_inner_self_eq_norm_sq (toE8 x), inner_toE8, ← two_mul_Q_E8]
  have htr : (Algebra.trace ℚ F (2 * Q_E8 x) : ℝ) =
      ∑ w : InfinitePlace F, realEmb w (2 * Q_E8 x) := by
    have h1 := inner_toE8 x x
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h1
    rw [two_mul_Q_E8, ← h1]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hB : realEmb w (B_E8 x x) = B_E8 (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i)) := by
      simp only [B_E8, map_sum, map_mul, map_intCast]
    rw [hB, B_E8_real_eq_dot_A_E8]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toE8, AE8_CLE_apply, sigma8_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      sq]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [map_mul, map_ofNat]

theorem norm_eF_Q_E8 (x : Fin 8 → F) (z : HilbertHalfSpace F) :
    ‖eF (Q_E8 x) z‖ =
      Real.exp (-Real.pi * ∑ w : InfinitePlace F, (z w).im *
        ∑ j : Fin 8, (toE8 x (w, j)) ^ 2) := by
  rw [eF, Complex.norm_exp]
  congr 1
  have him (w : InfinitePlace F) :
      (2 * (Real.pi : ℂ) * Complex.I * ((realEmb w (Q_E8 x) : ℂ) * (z w : ℂ))).re =
        -Real.pi * ((z w).im * ∑ j : Fin 8, (toE8 x (w, j)) ^ 2) := by
    have hQ : 2 * realEmb w (Q_E8 x) = ∑ j : Fin 8, (toE8 x (w, j)) ^ 2 := by
      have hw := B_E8_real_eq_dot_A_E8 (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i))
      have hB : realEmb w (2 * Q_E8 x) =
          B_E8 (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i)) := by
        rw [two_mul_Q_E8]; simp only [B_E8, map_sum, map_mul, map_intCast]
      rw [map_mul, map_ofNat] at hB
      rw [hB, hw]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [toE8, AE8_CLE_apply, sigma8_apply, Matrix.mulVec_apply, dotProduct, sq]
    rw [← hQ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re]
    ring
  rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [him, ← Finset.mul_sum]

end TotallyReal

end Lib.HilbertModularForms.Silliman.Theta
