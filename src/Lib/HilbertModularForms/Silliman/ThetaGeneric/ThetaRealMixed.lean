module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Silliman.Theta.AdelicTestFn
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Data
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Real Euclidean space and canonical embedding for `ThetaLatticeData`

Defines `LatReal F m := EuclideanSpace ℝ (InfinitePlace F × Fin (m + m))`, the equivalence
`realMixedEquiv` with `mixedSpace F` for totally real `F`, and the `D.A` continuous linear
automorphism `A_CLE D` with `det = 1`, together with the embedding `toLat D` and its norm/inner
product identities in terms of `Q_mat D.G` and `B_mat D.G`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding
open scoped Matrix nonZeroDivisors NumberField RealInnerProductSpace

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

variable {F : Type} [Field F] [NumberField F]

/-- Euclidean space `ℝ^{InfinitePlace F × Fin (m + m)}` carrying the global lattice. -/
abbrev LatReal (F : Type) [Field F] [NumberField F] (m : ℕ) :=
  EuclideanSpace ℝ (InfinitePlace F × Fin (m + m))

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

/-! ### `sigmaLat`, `A_CLE`, and `toLat` -/

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Raw canonical embedding `(Fin (m + m) → F) → LatReal F m` (before `D.A`). -/
def sigmaLat {m : ℕ} (x : Fin (m + m) → F) : LatReal F m :=
  WithLp.toLp 2 fun q : InfinitePlace F × Fin (m + m) ↦ realEmb q.1 (x q.2)

@[simp]
theorem sigmaLat_apply {m : ℕ} (x : Fin (m + m) → F) (q : InfinitePlace F × Fin (m + m)) :
    sigmaLat x q = realEmb q.1 (x q.2) := rfl

theorem sigmaLat_add {m : ℕ} (x y : Fin (m + m) → F) :
    sigmaLat (x + y) = sigmaLat x + sigmaLat y := by
  ext q; simp [sigmaLat, map_add]

theorem sigmaLat_neg {m : ℕ} (x : Fin (m + m) → F) :
    sigmaLat (-x) = -sigmaLat x := by
  ext q; simp [sigmaLat, map_neg]

end TotallyReal

/-- Block-diagonal continuous linear automorphism of `LatReal F m` applying `D.A` at each place. -/
def A_CLE {m p : ℕ} (D : ThetaLatticeData m p F) : LatReal F m ≃L[ℝ] LatReal F m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 fun q ↦ ∑ i : Fin (m + m), D.A q.2 i * u (q.1, i)
      invFun := fun u ↦ WithLp.toLp 2 fun q ↦ ∑ i : Fin (m + m), D.A⁻¹ q.2 i * u (q.1, i)
      map_add' := fun u v ↦ by
        ext q; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext q; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      left_inv := fun u ↦ by
        have hu : IsUnit D.A.det := by rw [D.hA_det]; exact isUnit_one
        ext q
        change ∑ i : Fin (m + m), D.A⁻¹ q.2 i * ∑ j : Fin (m + m), D.A i j * u (q.1, j) = u q
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hmul (j : Fin (m + m)) : ∑ i : Fin (m + m), D.A⁻¹ q.2 i * D.A i j =
            if q.2 = j then 1 else 0 := by
          have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul D.A hu) q.2) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
        simp_rw [← Finset.sum_mul, hmul]
        simp
      right_inv := fun u ↦ by
        have hu : IsUnit D.A.det := by rw [D.hA_det]; exact isUnit_one
        ext q
        change ∑ i : Fin (m + m), D.A q.2 i * ∑ j : Fin (m + m), D.A⁻¹ i j * u (q.1, j) = u q
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hmul (j : Fin (m + m)) : ∑ i : Fin (m + m), D.A q.2 i * D.A⁻¹ i j =
            if q.2 = j then 1 else 0 := by
          have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv D.A hu) q.2) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
        simp_rw [← Finset.sum_mul, hmul]
        simp }

theorem A_CLE_apply {m p : ℕ} (D : ThetaLatticeData m p F) (u : LatReal F m)
    (q : InfinitePlace F × Fin (m + m)) :
    (A_CLE D u) q = ∑ i : Fin (m + m), D.A q.2 i * u (q.1, i) := rfl

theorem A_CLE_det {m p : ℕ} (D : ThetaLatticeData m p F) :
    (A_CLE D).toLinearMap.det = 1 := by
  classical
  let o := EuclideanSpace.basisFun (InfinitePlace F × Fin (m + m)) ℝ
  let M0 : Matrix (Fin (m + m) × InfinitePlace F) (Fin (m + m) × InfinitePlace F) ℝ :=
    Matrix.blockDiagonal (fun _ : InfinitePlace F ↦ D.A)
  let M : Matrix (InfinitePlace F × Fin (m + m)) (InfinitePlace F × Fin (m + m)) ℝ :=
    M0.submatrix Prod.swap Prod.swap
  have hmat : LinearMap.toMatrix o.toBasis o.toBasis (A_CLE D).toLinearMap = M := by
    ext ⟨w₁, j₁⟩ ⟨w₂, j₂⟩
    rw [LinearMap.toMatrix_apply]
    change (A_CLE D (o (w₂, j₂))) (w₁, j₁) = M (w₁, j₁) (w₂, j₂)
    rw [A_CLE_apply]
    have ho (q : InfinitePlace F × Fin (m + m)) :
        (o (w₂, j₂)) q = if q.1 = w₂ ∧ q.2 = j₂ then 1 else 0 := by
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
  change (M0.reindex (Equiv.prodComm (Fin (m + m)) (InfinitePlace F))
    (Equiv.prodComm (Fin (m + m)) (InfinitePlace F))).det = 1
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  exact Finset.prod_eq_one fun _ _ ↦ D.hA_det

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Euclidean embedding `toLat D x = A_CLE D (sigmaLat x)` for `x : Fin (m + m) → F`. -/
def toLat {m p : ℕ} (D : ThetaLatticeData m p F) (x : Fin (m + m) → F) : LatReal F m :=
  A_CLE D (sigmaLat x)

theorem toLat_add {m p : ℕ} (D : ThetaLatticeData m p F) (x y : Fin (m + m) → F) :
    toLat D (x + y) = toLat D x + toLat D y := by
  rw [toLat, sigmaLat_add, map_add]; rfl

theorem toLat_neg {m p : ℕ} (D : ThetaLatticeData m p F) (x : Fin (m + m) → F) :
    toLat D (-x) = -toLat D x := by
  rw [toLat, sigmaLat_neg, map_neg]; rfl

theorem inner_toLat {m p : ℕ} (D : ThetaLatticeData m p F) (x y : Fin (m + m) → F) :
    ⟪toLat D x, toLat D y⟫ = (Algebra.trace ℚ F (B_mat D.G x y) : ℝ) := by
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
  have hw := D.B_real_eq_dot (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (y i))
  have hB : realEmb w (B_mat D.G x y) =
      B_mat D.G (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (y i)) := by
    simp only [B_mat, map_sum, map_mul, map_intCast]
  rw [hB, hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toLat, A_CLE_apply, sigmaLat_apply,
    Matrix.mulVec_apply, dotProduct, Matrix.row_apply, mul_comm]

theorem norm_sq_toLat {m p : ℕ} (D : ThetaLatticeData m p F) (x : Fin (m + m) → F) :
    ‖toLat D x‖ ^ 2 = 2 * ∑ w : InfinitePlace F, realEmb w (Q_mat D.G x) := by
  rw [← real_inner_self_eq_norm_sq (toLat D x), inner_toLat,
    ← two_mul_Q_mat D.G D.hG_symm D.hG_even]
  have htr : (Algebra.trace ℚ F (2 * Q_mat D.G x) : ℝ) =
      ∑ w : InfinitePlace F, realEmb w (2 * Q_mat D.G x) := by
    have h1 := inner_toLat D x x
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h1
    rw [two_mul_Q_mat D.G D.hG_symm D.hG_even, ← h1]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hB : realEmb w (B_mat D.G x x) =
        B_mat D.G (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i)) := by
      simp only [B_mat, map_sum, map_mul, map_intCast]
    rw [hB, D.B_real_eq_dot]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toLat, A_CLE_apply, sigmaLat_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, sq]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [map_mul, map_ofNat]

theorem norm_eF_Q_mat {m p : ℕ} (D : ThetaLatticeData m p F) (x : Fin (m + m) → F)
    (z : HilbertHalfSpace F) :
    ‖eF (Q_mat D.G x) z‖ =
      Real.exp (-Real.pi * ∑ w : InfinitePlace F, (z w).im *
        ∑ j : Fin (m + m), (toLat D x (w, j)) ^ 2) := by
  rw [eF, Complex.norm_exp]
  congr 1
  have him (w : InfinitePlace F) :
      (2 * (Real.pi : ℂ) * Complex.I * ((realEmb w (Q_mat D.G x) : ℂ) * (z w : ℂ))).re =
        -Real.pi * ((z w).im * ∑ j : Fin (m + m), (toLat D x (w, j)) ^ 2) := by
    have hQ : 2 * realEmb w (Q_mat D.G x) = ∑ j : Fin (m + m), (toLat D x (w, j)) ^ 2 := by
      have hw := D.B_real_eq_dot (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i))
      have hB : realEmb w (2 * Q_mat D.G x) =
          B_mat D.G (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i)) := by
        rw [two_mul_Q_mat D.G D.hG_symm D.hG_even]
        simp only [B_mat, map_sum, map_mul, map_intCast]
      rw [map_mul, map_ofNat] at hB
      rw [hB, hw]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [toLat, A_CLE_apply, sigmaLat_apply, Matrix.mulVec_apply, dotProduct, sq]
    rw [← hQ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re]
    ring
  rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [him, ← Finset.mul_sum]

end TotallyReal

end Lib.HilbertModularForms.Silliman.ThetaGeneric
