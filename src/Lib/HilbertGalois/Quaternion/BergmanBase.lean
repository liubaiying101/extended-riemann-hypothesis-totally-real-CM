module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.Tactic.TypeStar

/-!
# Holomorphic Bergman kernel: definitions, symmetry, holomorphy, and `GL₂⁺` equivariance

Zero-`sorry` base module split from `BergmanKernel.lean`:
* `bergmanFactor1D`, `bergmanKernel`, `prodIm`.
* Proved: `sub_conj_ne_zero`, `bergmanFactor1D_conj_symm`, `bergmanKernel_conj_symm`,
  `isHolomorphic_bergmanKernel`, `bergmanFactor1D_smul`, `bergmanKernel_smul`, `prod_rpow_eq`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

/-- 1-dimensional Bergman kernel factor `((z - conj w) / (2i))^{-k}` on `ℍ × ℍ`. -/
def bergmanFactor1D (k : ℕ) (z w : UpperHalfPlane) : ℂ :=
  (((z : ℂ) - conj (w : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))

/-- Holomorphic Bergman kernel `K_k(z, w) = ((k - 1)/(4π))^g ∏_τ ((z_τ - conj w_τ)/(2i))^{-k}`
on `HilbertHalfSpace F`. -/
def bergmanKernel (F : Type*) [Field F] [NumberField F] (k : ℕ)
    (z w : HilbertHalfSpace F) : ℂ :=
  ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) *
    ∏ τ : InfinitePlace F, bergmanFactor1D k (z τ) (w τ)

/-- The product of imaginary parts `∏_τ Im(z_τ)` on `HilbertHalfSpace F`. -/
def prodIm (z : HilbertHalfSpace F) : ℝ :=
  ∏ τ : InfinitePlace F, (z τ).im

theorem sub_conj_ne_zero (z w : UpperHalfPlane) :
    (z : ℂ) - conj (w : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add,
    UpperHalfPlane.coe_im] at him
  linarith [z.im_pos, w.im_pos]

theorem bergmanFactor1D_conj_symm (k : ℕ) (z w : UpperHalfPlane) :
    conj (bergmanFactor1D k z w) = bergmanFactor1D k w z := by
  simp only [bergmanFactor1D, map_zpow₀, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I,
    Complex.conj_conj]
  congr 1; ring

theorem bergmanKernel_conj_symm (k : ℕ) (z w : HilbertHalfSpace F) :
    conj (bergmanKernel F k z w) = bergmanKernel F k w z := by
  simp only [bergmanKernel, map_mul, map_pow, map_prod, bergmanFactor1D_conj_symm]
  rw [show (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) = (((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ)) by
    push_cast; rfl, Complex.conj_ofReal]

theorem isHolomorphic_bergmanKernel (k : ℕ) (w : HilbertHalfSpace F) :
    IsHolomorphic (fun z ↦ bergmanKernel F k z w) := by
  have hprod : DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) *
        ∏ τ : InfinitePlace F, ((z τ - conj (w τ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)))
      (halfSpaceSet F) := by
    refine (differentiableOn_const _).mul ?_
    induction (Finset.univ : Finset (InfinitePlace F)) using Finset.cons_induction with
    | empty => simp [differentiableOn_const]
    | cons τ s hτ ih =>
      simp_rw [Finset.prod_cons]
      refine DifferentiableOn.mul ?_ ih
      have hcoord : DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦ z τ) (halfSpaceSet F) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ).differentiable.differentiableOn
      have h1d : DifferentiableOn ℂ
          (fun ζ : ℂ ↦ ((ζ - conj (w τ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))) {ζ : ℂ | 0 < ζ.im} := by
        refine (((differentiableOn_id.sub (differentiableOn_const _)).div_const _).zpow
          (Or.inl fun ζ (hζ : 0 < ζ.im) ↦ div_ne_zero (fun h0 ↦ ?_) (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add,
          UpperHalfPlane.coe_im] at him
        linarith [(w τ).im_pos]
      exact h1d.comp hcoord fun z hz ↦ hz τ
  refine hprod.congr fun z hz ↦ ?_
  simp only [bergmanKernel, bergmanFactor1D]
  congr 2; ext τ
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz τ), UpperHalfPlane.coe_mk]

theorem bergmanFactor1D_smul (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (z w : UpperHalfPlane) :
    bergmanFactor1D k (g • z) (g • w) *
      ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z) ^ (-(k : ℤ))) *
      conj ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g w) ^ (-(k : ℤ))) =
      bergmanFactor1D k z w := by
  have hdz : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hdw : conj (UpperHalfPlane.denom g w) ≠ 0 := by simp [UpperHalfPlane.denom_ne_zero]
  have hdet0 : (g.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hmob : ((g • z : UpperHalfPlane) : ℂ) - conj ((g • w : UpperHalfPlane) : ℂ) =
      (g.det : ℂ) * ((z : ℂ) - conj (w : ℂ)) /
        (UpperHalfPlane.denom g z * conj (UpperHalfPlane.denom g w)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, UpperHalfPlane.coe_smul_of_det_pos hg, map_div₀]
    field_simp [hdz, hdw]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, map_add, map_mul, Complex.conj_ofReal,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  have hbase : (((g • z : UpperHalfPlane) : ℂ) - conj ((g • w : UpperHalfPlane) : ℂ)) / (2 * Complex.I) =
      ((g.det : ℂ) / (UpperHalfPlane.denom g z * conj (UpperHalfPlane.denom g w))) *
        (((z : ℂ) - conj (w : ℂ)) / (2 * Complex.I)) := by rw [hmob]; ring
  have hdet_pow : (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      conj (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (g.det : ℂ) ^ k := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hg, add_halves,
      Real.rpow_natCast, Complex.ofReal_pow]
  simp only [bergmanFactor1D, hbase, zpow_neg, zpow_natCast, map_mul, map_inv₀, map_pow]
  rw [mul_pow, div_pow, div_pow, mul_pow]
  have hne : (z : ℂ) - conj (w : ℂ) ≠ 0 := sub_conj_ne_zero z w
  have hpow : ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z ^ k)⁻¹) *
      (conj (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (conj (UpperHalfPlane.denom g w) ^ k)⁻¹) =
      ((g.det : ℂ) ^ k) * ((UpperHalfPlane.denom g z ^ k)⁻¹ * (conj (UpperHalfPlane.denom g w) ^ k)⁻¹) := by
    rw [mul_mul_mul_comm, hdet_pow]
  rw [mul_assoc, hpow]
  field_simp [hdet0, hdz, hdw, hne]

theorem prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a t))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

theorem bergmanKernel_smul [NumberField.IsTotallyReal F] (k : ℕ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (z w : HilbertHalfSpace F) :
    bergmanKernel F k (γ • z) (γ • w) *
      automorphyFactor (k : ℤ) γ z * conj (automorphyFactor (k : ℤ) γ w) =
      bergmanKernel F k z w := by
  have hdet_pos : ∀ τ, 0 < ((toGLReal τ γ).det : ℝ) := toGLReal_det_pos hγ
  have hdet_eq : ∀ τ, ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := fun τ ↦ by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_eq τ ▸ hdet_pos τ
  have hrpow : (∏ τ : InfinitePlace F, ((toGLReal τ γ).det : ℝ)) ^ ((k : ℝ) / 2) =
      ∏ τ : InfinitePlace F, ((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) :=
    prod_rpow_eq _ _ (fun τ _ ↦ (hdet_pos τ).le) _
  have hdet_prod : detNormFactor (k : ℤ) γ =
      ∏ τ : InfinitePlace F, ((((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [detNormFactor, Int.cast_natCast, abs_of_pos hnorm_pos, ← prod_realEmb_eq_norm]
    simp_rw [← hdet_eq]; rw [hrpow, Complex.ofReal_prod]
  simp only [bergmanKernel, automorphyFactor, hdet_prod, map_mul, map_prod,
    ← Finset.prod_mul_distrib, HilbertModularForms.smul_apply]
  rw [mul_assoc (((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) ^ Fintype.card (InfinitePlace F)),
    mul_assoc (((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) ^ Fintype.card (InfinitePlace F))]
  congr 1
  calc ((∏ x, bergmanFactor1D k (toGLReal x γ • z x) (toGLReal x γ • w x)) *
          ∏ x, ((((toGLReal x γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            UpperHalfPlane.denom (toGLReal x γ) (z x) ^ (-(k : ℤ))) *
        ∏ x, conj ((((toGLReal x γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
          conj (UpperHalfPlane.denom (toGLReal x γ) (w x) ^ (-(k : ℤ)))
      = ∏ τ, (bergmanFactor1D k (toGLReal τ γ • z τ) (toGLReal τ γ • w τ) *
            ((((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
              UpperHalfPlane.denom (toGLReal τ γ) (z τ) ^ (-(k : ℤ))) *
          (conj ((((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            conj (UpperHalfPlane.denom (toGLReal τ γ) (w τ) ^ (-(k : ℤ)))) := by
          simp_rw [Finset.prod_mul_distrib]; ring
    _ = ∏ τ, bergmanFactor1D k (z τ) (w τ) := Finset.prod_congr rfl fun τ _ ↦ by
          simpa [map_mul, mul_assoc] using bergmanFactor1D_smul k (hdet_pos τ) (z τ) (w τ)

end Lib.HilbertGalois
