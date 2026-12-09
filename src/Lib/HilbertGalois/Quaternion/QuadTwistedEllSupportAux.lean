module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Field-generic ingredients for finiteness of twisted elliptic orbits

Generic (untwisted) lemmas over a totally real field `K`, used in `QuadTwistedEllSupport`:

* `uhp_smul_bounds_TES`, `hilbert_smul_bounds_TES`: entry inequalities for `η • w = w'`.
* `real_bounds_TES`: the resulting archimedean bounds when `w, w'` lie in a Siegel set.
* `exists_balanced_unit_TES`: balancing the determinant of any `η ∈ GL₂⁺(K)` by a central unit.
* `exists_prod_det_bound_TES`: the norm of `det γ` is bounded on the support of
  `γ ↦ φ(h₁ γ h₂)`.
* `isIntegral_of_diagEmb_factor_TES`, `smul_mid_mem_Ô_TES`: bounded denominators.
* `ellSupportToGL`: reconstruction of a matrix from `(a, c, d, det)`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- If `M • z = z'` with `det M > 0`, then `c² y y' ≤ D`, `(c x + d)² y' ≤ D y` and
`(a - c x')² y ≤ D y'`. -/
theorem uhp_smul_bounds_TES {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ)) {z z' : UpperHalfPlane}
    (h : M • z = z') :
    (M.1 1 0) ^ 2 * z.im * z'.im ≤ (M.det : ℝ) ∧
      (M.1 1 0 * z.re + M.1 1 1) ^ 2 * z'.im ≤ (M.det : ℝ) * z.im ∧
      (M.1 0 0 - M.1 1 0 * z'.re) ^ 2 * z.im ≤ (M.det : ℝ) * z'.im := by
  have hdz : UpperHalfPlane.denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
  have hc : ((M • z : UpperHalfPlane) : ℂ) = (z' : ℂ) := by rw [h]
  rw [UpperHalfPlane.coe_smul_of_det_pos hM, div_eq_iff hdz] at hc
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom] at hc
  have hdet : (M.det : ℝ) = M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hy := z.im_pos
  have hy' := z'.im_pos
  rw [hdet] at hM ⊢
  generalize M.1 0 0 = a, M.1 0 1 = b, M.1 1 0 = c, M.1 1 1 = d at hc hM ⊢
  have hre : a * z.re + b = z'.re * (c * z.re + d) - z'.im * (c * z.im) := by
    have := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im] at this
    linarith
  have him : a * z.im = z'.re * (c * z.im) + z'.im * (c * z.re + d) := by
    have := congrArg Complex.im hc
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im] at this
    linarith
  generalize z.re = x, z.im = y, z'.re = x', z'.im = y' at hre him hy hy' ⊢
  have hI1 : (a * d - b * c) * y = y' * ((c * x + d) ^ 2 + (c * y) ^ 2) := by
    linear_combination (-(c * y)) * hre + (c * x + d) * him
  have hP1 : (a - c * x') * (c * x + d) + c * y' * (c * y) = a * d - b * c := by
    linear_combination c * hre
  have hP2 : (a - c * x') * (c * y) - c * y' * (c * x + d) = 0 := by
    linear_combination c * him
  have hI2 : ((a - c * x') ^ 2 + (c * y') ^ 2) * ((c * x + d) ^ 2 + (c * y) ^ 2) =
      (a * d - b * c) ^ 2 := by
    have hP2sq : ((a - c * x') * (c * y) - c * y' * (c * x + d)) ^ 2 = 0 := by
      rw [hP2]; norm_num
    rw [← hP1]; linear_combination hP2sq
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hy
    nlinarith [mul_nonneg hy'.le (sq_nonneg (c * x + d))]
  · nlinarith [mul_nonneg hy'.le (sq_nonneg (c * y))]
  · refine le_of_mul_le_mul_right ?_ hM
    have h3 : (a - c * x') ^ 2 * y * (a * d - b * c) =
        (a - c * x') ^ 2 * ((c * x + d) ^ 2 + (c * y) ^ 2) * y' := by
      linear_combination (a - c * x') ^ 2 * hI1
    have h4 : (a * d - b * c) * y' * (a * d - b * c) =
        ((a - c * x') ^ 2 + (c * y') ^ 2) * ((c * x + d) ^ 2 + (c * y) ^ 2) * y' := by
      linear_combination (-y') * hI2
    rw [h3, h4]
    have h5 : 0 ≤ (c * y') ^ 2 * ((c * x + d) ^ 2 + (c * y) ^ 2) * y' := by positivity
    linarith

/-- From the entry inequalities and Siegel-set membership of both points: bounds for `c`, and for
`a, d` once `c` is bounded away from `0`. -/
theorem real_bounds_TES {a c d D x y x' y' y₀ R B Mc : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y)
    (hy' : y₀ ≤ y') (hx : |x| ≤ R) (hx' : |x'| ≤ R) (hD : 0 < D) (hDB : D ≤ B)
    (h1 : c ^ 2 * y * y' ≤ D) (h2 : (c * x + d) ^ 2 * y' ≤ D * y)
    (h3 : (a - c * x') ^ 2 * y ≤ D * y') :
    |c| ≤ Real.sqrt B / y₀ ∧ (c ≠ 0 → |c|⁻¹ ≤ Mc →
      |a| ≤ Real.sqrt (B * (B * Mc ^ 2 / y₀) / y₀) + R * (Real.sqrt B / y₀) ∧
      |d| ≤ Real.sqrt (B * (B * Mc ^ 2 / y₀) / y₀) + R * (Real.sqrt B / y₀)) := by
  have hypos : 0 < y := hy₀.trans_le hy
  have hy'pos : 0 < y' := hy₀.trans_le hy'
  have hB : 0 ≤ B := hD.le.trans hDB
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hyy : y₀ * y₀ ≤ y * y' := mul_le_mul hy hy' hy₀.le hypos.le
  have hc : |c| ≤ Real.sqrt B / y₀ := by
    rw [le_div_iff₀ hy₀, ← abs_of_pos hy₀, ← abs_mul]
    refine Real.abs_le_sqrt ?_
    nlinarith [mul_le_mul_of_nonneg_left hyy (sq_nonneg c)]
  refine ⟨hc, fun hc0 hM ↦ ?_⟩
  have hcpos : 0 < |c| := abs_pos.mpr hc0
  have hMc : 1 ≤ c ^ 2 * Mc ^ 2 := by
    have h1' : 1 ≤ Mc * |c| := (inv_le_iff_one_le_mul₀ hcpos).mp hM
    have h2' : 1 ≤ (Mc * |c|) ^ 2 := one_le_pow₀ h1'
    rw [mul_pow, sq_abs] at h2'; linarith
  have hyyB : y * y' ≤ B * Mc ^ 2 := by
    have h4 : y * y' ≤ y * y' * (c ^ 2 * Mc ^ 2) :=
      le_mul_of_one_le_right (mul_pos hypos hy'pos).le hMc
    have h5 : c ^ 2 * y * y' * Mc ^ 2 ≤ B * Mc ^ 2 :=
      mul_le_mul_of_nonneg_right (h1.trans hDB) (sq_nonneg Mc)
    linarith
  set Y : ℝ := B * Mc ^ 2 / y₀ with hY
  have hyY : y ≤ Y := by
    rw [hY, le_div_iff₀ hy₀]
    nlinarith [mul_le_mul_of_nonneg_left hy' hypos.le]
  have hy'Y : y' ≤ Y := by
    rw [hY, le_div_iff₀ hy₀]
    nlinarith [mul_le_mul_of_nonneg_right hy hy'pos.le]
  have key : ∀ t s s' : ℝ, t ^ 2 * s' ≤ D * s → y₀ ≤ s' → s ≤ Y → 0 ≤ s →
      |t| ≤ Real.sqrt (B * Y / y₀) := fun t s s' ht hs' hs hs0 ↦ by
    refine Real.abs_le_sqrt ?_
    rw [le_div_iff₀ hy₀]
    have h6 : t ^ 2 * y₀ ≤ t ^ 2 * s' := mul_le_mul_of_nonneg_left hs' (sq_nonneg t)
    have h7 : D * s ≤ B * Y := mul_le_mul hDB hs hs0 hB
    linarith
  have hd1 := key _ _ _ h2 hy' hyY hypos.le
  have ha1 := key _ _ _ h3 hy hy'Y hy'pos.le
  have hcx : |c * x| ≤ R * (Real.sqrt B / y₀) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hx hc (abs_nonneg c) hR
  have hcx' : |c * x'| ≤ R * (Real.sqrt B / y₀) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hx' hc (abs_nonneg c) hR
  constructor
  · calc |a| = |(a - c * x') + c * x'| := by ring_nf
      _ ≤ |a - c * x'| + |c * x'| := abs_add_le _ _
      _ ≤ _ := add_le_add ha1 hcx'
  · calc |d| = |(c * x + d) - c * x| := by ring_nf
      _ ≤ |c * x + d| + |c * x| := abs_sub _ _
      _ ≤ _ := add_le_add hd1 hcx

section Field

variable {K : Type*} [Field K]

/-- Entries of `M * scalar c`. -/
theorem coe_mul_scalar_apply_TES (M : GL (Fin 2) K) (c : Kˣ) (i j : Fin 2) :
    ((M * Matrix.GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) i j = M.1 i j * c := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]

/-- Scalar matrices are central. -/
theorem scalar_comm_TES (a : Kˣ) (M : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- The matrix with first column `(a, c)`, lower right entry `d` and determinant `D`. -/
def ellSupportToGL (p : K × K × K × K) : GL (Fin 2) K :=
  if h : p.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 then
    Matrix.GeneralLinearGroup.mk''
      !![p.1, (p.1 * p.2.2.1 - p.2.2.2) / p.2.1; p.2.1, p.2.2.1]
      (by simpa [Matrix.det_fin_two, div_mul_cancel₀ _ h.1] using isUnit_iff_ne_zero.mpr h.2)
  else 1

theorem ellSupportToGL_eq (η : GL (Fin 2) K) (h10 : η.1 1 0 ≠ 0) :
    ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : K)) = η := by
  dsimp only [ellSupportToGL]; split_ifs with h; swap; · exact absurd ⟨h10, η.det.ne_zero⟩ h
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.det_fin_two]
  field_simp [h10]; ring

end Field

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

theorem realEmb_det_pos_TES {γ : GL (Fin 2) K} (hγ : γ ∈ GL2Plus K) (τ : InfinitePlace K) :
    0 < realEmb τ (γ.det : K) := by
  have hdet : ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : K) := by
    simp [toGLReal, RingHom.map_det]
  exact hdet ▸ toGLReal_det_pos hγ τ

/-- Entry inequalities at the place `τ` for `η • w = w'`. -/
theorem hilbert_smul_bounds_TES {η : GL (Fin 2) K} (hη : η ∈ GL2Plus K)
    {w w' : HilbertHalfSpace K} (h : η • w = w') (τ : InfinitePlace K) :
    (realEmb τ (η.1 1 0)) ^ 2 * (w τ).im * (w' τ).im ≤ realEmb τ (η.det : K) ∧
      (realEmb τ (η.1 1 0) * (w τ).re + realEmb τ (η.1 1 1)) ^ 2 * (w' τ).im ≤
        realEmb τ (η.det : K) * (w τ).im ∧
      (realEmb τ (η.1 0 0) - realEmb τ (η.1 1 0) * (w' τ).re) ^ 2 * (w τ).im ≤
        realEmb τ (η.det : K) * (w' τ).im := by
  have hdet : ((toGLReal τ η).det : ℝ) = realEmb τ (η.det : K) := by
    simp [toGLReal, RingHom.map_det]
  have hτ : toGLReal τ η • w τ = w' τ := congrFun h τ
  have := uhp_smul_bounds_TES (toGLReal_det_pos hη τ) hτ
  rw [hdet] at this
  simpa [toGLReal] using this

/-- Every `η ∈ GL₂⁺(K)` has a multiple by a central unit of `K₁(𝔫)` with balanced determinant. -/
theorem exists_balanced_unit_TES (𝔫 : (Ideal (𝓞 K))⁰) :
    ∃ c_bal : ℝ, 0 < c_bal ∧ ∀ η : GL (Fin 2) K, η ∈ GL2Plus K →
      ∃ a : (𝓞 K)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom a) ∈ gl2CenterUnitsIn 𝔫 ∧
        ∀ τ : InfinitePlace K, realEmb τ ((η * Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom a)).det : K) ≤
          c_bal * (∏ v : InfinitePlace K, realEmb v (η.det : K)) ^
            (1 / (Fintype.card (InfinitePlace K) : ℝ)) := by
  obtain ⟨c_bal, hpos, hbal⟩ := exists_balanced_rep (F := K) 𝔫
  refine ⟨c_bal, hpos, fun η hη ↦ ?_⟩
  let E : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![0, -(η.det : K); 1, 0]
    (by convert η.det.isUnit; simp [Matrix.det_fin_two])
  have hEdet : E.det = η.det :=
    Units.ext (by simp [E, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two])
  have hE : IsTotallyImaginaryElliptic E := fun τ ↦ by
    have htr : Matrix.trace (E : Matrix (Fin 2) (Fin 2) K) = 0 := by
      simp [E, Matrix.trace_fin_two]
    rw [htr, hEdet, map_zero]; nlinarith [realEmb_det_pos_TES hη τ]
  obtain ⟨a, ha, hab⟩ := hbal E hE
  refine ⟨a, ha, fun τ ↦ ?_⟩
  have h1 := hab τ
  rwa [show (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom a) * E).det =
      (η * Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom a)).det from by
    rw [map_mul, map_mul, hEdet, mul_comm], hEdet] at h1

omit [IsTotallyReal K] in
theorem finIdeleNorm_inv_TES (x : 𝔸ᶠ[𝓞 K, K]ˣ) : finIdeleNorm x⁻¹ = (finIdeleNorm x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← finIdeleNorm_mul, inv_mul_cancel, finIdeleNorm_one]

omit [IsTotallyReal K] in
/-- A point of the support of `φ` is a listed coset representative times an element of `K₁`. -/
theorem exists_out_mul_of_ne_zero_TES {𝔫 : (Ideal (𝓞 K))⁰} {φ : GL (Fin 2) 𝔸ᶠ[𝓞 K, K] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) {x : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]} (hx : φ x ≠ 0) :
    ∃ q ∈ hφ.2.2.toFinset, ∃ k ∈ K1 𝔫, x = q.out * k := by
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) x
  refine ⟨QuotientGroup.mk x, ?_, (k₀⁻¹ : K1 𝔫).1, (k₀⁻¹).2, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    change φ (QuotientGroup.mk (s := K1 𝔫) x).out ≠ 0
    rwa [hk₀, hφ.2.1 k₀ k₀.2]
  · rw [hk₀, Subgroup.coe_inv]; group

/-- The norm of `det γ` is bounded on the support of `γ ↦ φ(h₁ γ h₂)`. -/
theorem exists_prod_det_bound_TES (𝔫 : (Ideal (𝓞 K))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 K, K] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (h₁ h₂ : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]) :
    ∃ C : ℝ, ∀ γ : GL (Fin 2) K, γ ∈ GL2Plus K → φ (h₁ * diagEmb γ * h₂) ≠ 0 →
      ∏ v : InfinitePlace K, realEmb v (γ.det : K) ≤ C := by
  refine ⟨∑ q ∈ hφ.2.2.toFinset, (finIdeleNorm (h₁⁻¹.det * q.out.det * h₂⁻¹.det))⁻¹,
    fun γ hγ hne ↦ ?_⟩
  obtain ⟨q, hq, k, hk, hx⟩ := exists_out_mul_of_ne_zero_TES hφ hne
  have hprod_pos : 0 < ∏ v : InfinitePlace K, realEmb v (γ.det : K) :=
    Finset.prod_pos fun v _ ↦ realEmb_det_pos_TES hγ v
  have hk_norm : finIdeleNorm k.det = 1 := by
    have hu : k.det ∈ integralUnits (𝓞 K) K := (det_K1 𝔫) ▸ Subgroup.mem_map_of_mem _ hk
    rw [← ker_toFractionalIdeal (R := 𝓞 K) (K := K), MonoidHom.mem_ker] at hu
    rw [finIdeleNorm, hu]; simp
  have hdet : (diagEmb γ).det = New.principalIdele γ.det := Units.ext <|
    (RingHom.map_det (algebraMap K 𝔸ᶠ[𝓞 K, K]) (γ : Matrix (Fin 2) (Fin 2) K)).symm
  have hq_det : h₁.det * New.principalIdele γ.det * h₂.det = q.out.det * k.det := by
    rw [← hdet, ← map_mul, ← map_mul, ← map_mul, hx]
  have hfin : finIdeleNorm (h₁⁻¹.det * q.out.det * h₂⁻¹.det) =
      finIdeleNorm (New.principalIdele γ.det) := by
    have h5 := congrArg finIdeleNorm hq_det
    simp only [finIdeleNorm_mul, hk_norm, mul_one] at h5
    simp only [map_inv, finIdeleNorm_mul, finIdeleNorm_inv_TES, ← h5]
    have h6 := (finIdeleNorm_pos h₁.det).ne'
    have h7 := (finIdeleNorm_pos h₂.det).ne'
    field_simp
  have hpf := finIdeleNorm_principal_mul_norm γ.det
  rw [Lib.HilbertModularForms.prod_realEmb_eq_norm] at hprod_pos ⊢
  rw [abs_of_pos hprod_pos, ← hfin] at hpf
  rw [eq_inv_of_mul_eq_one_right hpf]
  exact Finset.single_le_sum (f := fun q : GL (Fin 2) 𝔸ᶠ[𝓞 K, K] ⧸ K1 𝔫 ↦
    (finIdeleNorm (h₁⁻¹.det * q.out.det * h₂⁻¹.det))⁻¹)
    (fun q _ ↦ (inv_pos.mpr (finIdeleNorm_pos _)).le) hq

omit [IsTotallyReal K] in
theorem matrix_mul_mem_Ô_TES {A B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]}
    (hA : ∀ i j, A i j ∈ New.Ô K) (hB : ∀ i j, B i j ∈ New.Ô K) :
    ∀ i j, (A * B) i j ∈ New.Ô K := fun i j ↦ by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ mul_mem (hA i k) (hB k j)

omit [IsTotallyReal K] in
theorem k1_entries_mem_Ô_TES {𝔫 : (Ideal (𝓞 K))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]}
    (hu : u ∈ K1 𝔫) :
    ∀ i j : Fin 2, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) i j ∈ New.Ô K := by
  obtain ⟨hu_mem, _⟩ := (mem_level1_iff (K := K) (N := 𝔫.1)).mp hu
  exact fun i j ↦ New.mem_Ô.mpr fun v ↦ mem_integralAdeles.mp (hu_mem i j) v

omit [IsTotallyReal K] in
/-- The adelic scalar attached to a global unit. -/
theorem diagEmb_scalar_TES (aF : Kˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) aF) =
      scalarGL (Units.map (algebraMap K 𝔸ᶠ[𝓞 K, K]).toMonoidHom aF) :=
  Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL]

omit [IsTotallyReal K] in
theorem scalarGL_comm_TES (z : 𝔸ᶠ[𝓞 K, K]ˣ) (y : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]) :
    y * scalarGL z = scalarGL z * y :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp [scalarGL, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

omit [IsTotallyReal K] in
/-- Bounded denominators of `u₁ Q u₂ u₃ z` for `uᵢ ∈ K₁(𝔫)` and `z` a global integral unit. -/
theorem smul_mid_mem_Ô_TES {𝔫 : (Ideal (𝓞 K))⁰} {u₁ u₂ u₃ Q : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]}
    (hu₁ : u₁ ∈ K1 𝔫) (hu₂ : u₂ ∈ K1 𝔫) (hu₃ : u₃ ∈ K1 𝔫) (a : (𝓞 K)ˣ) (N₀ : ℕ)
    (hQ : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 K, K]) •
      (Q : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) i j ∈ New.Ô K) :
    ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 K, K]) • ((u₁ * Q * u₂ * u₃ *
      scalarGL (Units.map (algebraMap K 𝔸ᶠ[𝓞 K, K]).toMonoidHom
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom a)) : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) i j ∈ New.Ô K := by
  set z_a : 𝔸ᶠ[𝓞 K, K]ˣ := Units.map (algebraMap K 𝔸ᶠ[𝓞 K, K]).toMonoidHom
    (Units.map (algebraMap (𝓞 K) K).toMonoidHom a)
  have hza_int : (z_a : 𝔸ᶠ[𝓞 K, K]) ∈ New.Ô K := by
    change algebraMap K 𝔸ᶠ[𝓞 K, K] ((a : 𝓞 K) : K) ∈ New.Ô K
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K 𝔸ᶠ[𝓞 K, K]]; exact New.coe_mem_Ô _
  have hsc_mem : ∀ i j : Fin 2,
      (scalarGL z_a : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) i j ∈ New.Ô K := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, hza_int, zero_mem]
  have heq : (N₀ : 𝔸ᶠ[𝓞 K, K]) • ((u₁ * Q * u₂ * u₃ * scalarGL z_a :
      GL (Fin 2) 𝔸ᶠ[𝓞 K, K]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) =
      (u₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) *
        ((N₀ : 𝔸ᶠ[𝓞 K, K]) • (Q : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) *
        (u₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) *
        (u₃ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) *
        (scalarGL z_a : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]
  exact matrix_mul_mem_Ô_TES (matrix_mul_mem_Ô_TES (matrix_mul_mem_Ô_TES
    (matrix_mul_mem_Ô_TES (k1_entries_mem_Ô_TES hu₁) hQ) (k1_entries_mem_Ô_TES hu₂))
    (k1_entries_mem_Ô_TES hu₃)) hsc_mem

omit [IsTotallyReal K] in
/-- Bounded denominators of a global matrix from an adelic factorization. -/
theorem isIntegral_of_diagEmb_factor_TES {η : GL (Fin 2) K} {L M Rr : GL (Fin 2) 𝔸ᶠ[𝓞 K, K]}
    (N₀ : ℕ) (h : diagEmb η = L * M * Rr)
    (hL : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 K, K]) •
      (L : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) i j ∈ New.Ô K)
    (hM : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 K, K]) •
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) i j ∈ New.Ô K)
    (hR : ∀ i j : Fin 2, ((N₀ : 𝔸ᶠ[𝓞 K, K]) •
      (Rr : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) i j ∈ New.Ô K) (i j : Fin 2) :
    IsIntegral ℤ (((N₀ ^ 3 : ℕ) : K) * η.1 i j) := by
  have heq : ((N₀ ^ 3 : ℕ) : 𝔸ᶠ[𝓞 K, K]) •
      (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K]) =
      ((N₀ : 𝔸ᶠ[𝓞 K, K]) • (L : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) *
      ((N₀ : 𝔸ᶠ[𝓞 K, K]) • (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) *
      ((N₀ : 𝔸ᶠ[𝓞 K, K]) • (Rr : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 K, K])) := by
    rw [h]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1; push_cast; ring
  have htot := matrix_mul_mem_Ô_TES (matrix_mul_mem_Ô_TES hL hM) hR i j
  rw [← heq] at htot
  rw [← New.algebraMap_mem_Ô, map_mul, map_natCast]
  simpa [diagEmb, Matrix.smul_apply, smul_eq_mul] using htot

end Lib.HilbertGalois
