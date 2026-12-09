module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Tactic.TypeStar

/-!
# Hilbert upper half-space, slash action, and holomorphy

This file defines the Hilbert upper half-space `ℍ^F` for a totally real number field `F`, the
group `GL₂⁺(F)` of matrices with totally positive determinant, the Möbius action of `GL₂(F)` on
`ℍ^F`, the weight-`k` slash operator following Dasgupta–Kakde (eq. in §7.2.1), holomorphy on
`ℍ^F`, the exponential character `e_F(bz)`, and the filter `atImInfty` (`∀ w, Im z_w → ∞`).

## Main definitions

* `Lib.HilbertModularForms.HilbertHalfSpace`: `InfinitePlace F → UpperHalfPlane`.
* `Lib.HilbertModularForms.realEmb`: the real embedding `F →+* ℝ` at an infinite place.
* `Lib.HilbertModularForms.toGLReal`: the induced homomorphism `GL₂(F) →* GL₂(ℝ)`.
* `Lib.HilbertModularForms.GL2Plus`: matrices in `GL₂(F)` with totally positive determinant.
* `Lib.HilbertModularForms.slash`, `Lib.HilbertModularForms.slashLinear`: weight-`k` slash action.
* `Lib.HilbertModularForms.IsHolomorphic`: holomorphy on `{z : InfinitePlace F → ℂ | ∀ w, 0 < Im z_w}`.
* `Lib.HilbertModularForms.atImInfty`: the filter where every imaginary part tends to `+∞`.
* `Lib.HilbertModularForms.eF`: `exp(2πi ∑_w τ_w(b) z_w)`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace UpperHalfPlane
open scoped Matrix NumberField UpperHalfPlane

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The Hilbert upper half-space `ℍ^F`, indexed by infinite places of `F`. -/
abbrev HilbertHalfSpace (F : Type*) [Field F] [NumberField F] : Type _ :=
  InfinitePlace F → UpperHalfPlane

/-- `GL₂⁺(F)`: invertible `2 × 2` matrices over `F` with totally positive determinant. -/
def GL2Plus (F : Type*) [Field F] [NumberField F] : Subgroup (GL (Fin 2) F) :=
  Subgroup.comap Matrix.GeneralLinearGroup.det NumberField.totallyPositiveUnits

/-- Diagonal matrix `diag(a, b) ∈ GL₂(F)`. -/
def diagGLF (a b : Fˣ) : GL (Fin 2) F :=
  TauCeti.diagGL ![a, b]

/-- The open product of upper half-planes inside `InfinitePlace F → ℂ`. -/
def halfSpaceSet (F : Type*) [Field F] [NumberField F] : Set (InfinitePlace F → ℂ) :=
  {z | ∀ w, 0 < (z w).im}

/-- Holomorphy of a function on `ℍ^F`, expressed via `DifferentiableOn ℂ` on `halfSpaceSet F`. -/
def IsHolomorphic (φ : HilbertHalfSpace F → ℂ) : Prop :=
  DifferentiableOn ℂ
    (fun z : InfinitePlace F → ℂ ↦ φ fun w ↦ UpperHalfPlane.ofComplex (z w))
    (halfSpaceSet F)

/-- The filter on `ℍ^F` where `Im(z_w) → +∞` simultaneously at all infinite places `w`. -/
def atImInfty : Filter (HilbertHalfSpace F) :=
  Filter.comap (fun z w ↦ (z w).im) (Filter.pi fun _ ↦ Filter.atTop)

@[simp]
theorem mem_GL2Plus_iff {γ : GL (Fin 2) F} :
    γ ∈ GL2Plus F ↔ NumberField.IsTotallyPositive (γ.det : F) := by
  simp [GL2Plus]

theorem isOpen_halfSpaceSet : IsOpen (halfSpaceSet F) := by
  have h : halfSpaceSet F = ⋂ w : InfinitePlace F,
      (fun z : InfinitePlace F → ℂ ↦ (z w).im) ⁻¹' Set.Ioi 0 := by ext z; simp [halfSpaceSet]
  exact h ▸ isOpen_iInter_of_finite fun w ↦
    isOpen_Ioi.preimage (Complex.continuous_im.comp (continuous_apply w))

theorem isHolomorphic_const (c : ℂ) : IsHolomorphic (F := F) (fun _ ↦ c) :=
  differentiableOn_const c

theorem isHolomorphic_zero : IsHolomorphic (F := F) 0 :=
  isHolomorphic_const 0

theorem IsHolomorphic.add {φ ψ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) : IsHolomorphic (φ + ψ) :=
  DifferentiableOn.add hφ hψ

theorem IsHolomorphic.smul (c : ℂ) {φ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) : IsHolomorphic (c • φ) :=
  DifferentiableOn.const_smul hφ c

theorem IsHolomorphic.mul {φ ψ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) : IsHolomorphic (fun z ↦ φ z * ψ z) :=
  DifferentiableOn.mul hφ hψ

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- The real embedding `F →+* ℝ` attached to an infinite place of a totally real field. -/
def realEmb (w : InfinitePlace F) : F →+* ℝ :=
  embedding_of_isReal (IsTotallyReal.isReal w)

/-- The homomorphism `GL₂(F) →* GL₂(ℝ)` induced by the real embedding at `w`. -/
def toGLReal (w : InfinitePlace F) : GL (Fin 2) F →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (realEmb w)

/-- Action of `GL₂(F)` on `HilbertHalfSpace F` via componentwise Möbius transformations. -/
instance instMulActionGLHalfSpace : MulAction (GL (Fin 2) F) (HilbertHalfSpace F) where
  smul γ z w := toGLReal w γ • z w
  one_smul z := funext fun w ↦ show toGLReal w 1 • z w = z w by rw [map_one, one_smul]
  mul_smul γ₁ γ₂ z := funext fun w ↦
    show toGLReal w (γ₁ * γ₂) • z w = toGLReal w γ₁ • (toGLReal w γ₂ • z w) by
      rw [map_mul, mul_smul]

/-- Horizontal translation `z ↦ z + x` on `ℍ^F` by `x ∈ F`. -/
def addReal (x : F) (z : HilbertHalfSpace F) : HilbertHalfSpace F :=
  fun w ↦ realEmb w x +ᵥ z w

/-- The real norm factor `|N_{F/ℚ}(det γ)|^{k/2}` viewed in `ℂ`. -/
def detNormFactor (k : ℤ) (γ : GL (Fin 2) F) : ℂ :=
  ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ)

/-- The weight-`k` automorphy factor `|N det γ|^{k/2} ∏_w (c_w z_w + d_w)^{-k}`. -/
def automorphyFactor (k : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) : ℂ :=
  detNormFactor k γ * ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k)

/-- Dasgupta–Kakde weight-`k` slash operator (DK §7.2.1):
`(φ ∣_k γ)(z) = |N det γ|^{k/2} ∏_w (c_w z_w + d_w)^{-k} φ(γ • z)`. -/
def slash (k : ℤ) (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) : HilbertHalfSpace F → ℂ :=
  fun z ↦ automorphyFactor k γ z * φ (γ • z)

/-- The weight-`k` slash operator as a `ℂ`-linear endomorphism of `HilbertHalfSpace F → ℂ`. -/
def slashLinear (k : ℤ) (γ : GL (Fin 2) F) :
    (HilbertHalfSpace F → ℂ) →ₗ[ℂ] (HilbertHalfSpace F → ℂ) where
  toFun := slash k γ
  map_add' φ ψ := funext fun z ↦ by simp [slash, mul_add]
  map_smul' c φ := funext fun z ↦ by simp [slash, mul_left_comm]

/-- The Hilbert additive exponential `e_F(bz) = exp(2πi ∑_w τ_w(b) z_w)` (DK eq. (89)). -/
def eF (b : F) (z : HilbertHalfSpace F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w b : ℂ) * (z w : ℂ))

@[simp]
theorem smul_apply (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    (γ • z) w = toGLReal w γ • z w :=
  rfl

theorem toGLReal_det_pos {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (w : InfinitePlace F) :
    0 < ((toGLReal w γ).det : ℝ) := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff] at hγ
  have hdet : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
    change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
      realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
    rw [RingHom.map_det]
  rw [hdet]
  exact hγ w (IsTotallyReal.isReal w)

@[simp]
theorem slashLinear_apply (k : ℤ) (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) :
    slashLinear k γ φ = slash k γ φ :=
  rfl

@[simp]
theorem slash_one (k : ℤ) (φ : HilbertHalfSpace F → ℂ) : slash k 1 φ = φ := by
  ext z
  simp [slash, automorphyFactor, detNormFactor]

omit [NumberField.IsTotallyReal F] in
private theorem detNormFactor_mul (k : ℤ) (γ₁ γ₂ : GL (Fin 2) F) :
    detNormFactor k (γ₁ * γ₂) = detNormFactor k γ₁ * detNormFactor k γ₂ := by
  simp only [detNormFactor, map_mul, Units.val_mul, Rat.cast_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul]

theorem slash_mul (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F} (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F)
    (φ : HilbertHalfSpace F → ℂ) :
    slash k (γ₁ * γ₂) φ = slash k γ₂ (slash k γ₁ φ) := by
  let _ := hγ₁
  ext z
  simp only [slash, automorphyFactor, mul_smul]
  have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w (γ₁ * γ₂)) (z w)) ^ (-k) =
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ₁) ((γ₂ • z) w)) ^ (-k)) *
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ₂) (z w)) ^ (-k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hσ : UpperHalfPlane.σ (toGLReal w γ₂) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ₂ w)]
    rw [map_mul, UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply,
      smul_apply, mul_zpow]
  rw [detNormFactor_mul, hprod]
  ring

theorem slash_add_weight (k₁ k₂ : ℤ) (γ : GL (Fin 2) F) (φ₁ φ₂ : HilbertHalfSpace F → ℂ) :
    slash (k₁ + k₂) γ (fun z ↦ φ₁ z * φ₂ z) = fun z ↦ slash k₁ γ φ₁ z * slash k₂ γ φ₂ z := by
  ext z
  simp only [slash, automorphyFactor]
  have hdet : detNormFactor (k₁ + k₂) γ = detNormFactor k₁ γ * detNormFactor k₂ γ := by
    have hne : |(Algebra.norm ℚ (γ.det : F) : ℝ)| ≠ 0 := by
      rw [abs_ne_zero, Rat.cast_ne_zero]
      exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
    simp only [detNormFactor, Int.cast_add, add_div,
      Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) hne.symm), Complex.ofReal_mul]
  have hprod : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k₁ + k₂)) =
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k₁)) *
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k₂)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _)]
  rw [hdet, hprod]
  ring

private theorem prod_realEmb_eq_norm (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

theorem automorphyFactor_scalar (k : ℤ) (α : Fˣ) (z : HilbertHalfSpace F) :
    automorphyFactor k (Matrix.GeneralLinearGroup.scalar (Fin 2) α) z =
      if 0 < Algebra.norm ℚ (α : F) then 1 else (-1 : ℂ) ^ k := by
  simp only [automorphyFactor]
  have hdet : detNormFactor k (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
      ((|(Algebra.norm ℚ (α : F) : ℝ)| ^ k : ℝ) : ℂ) := by
    have hdet_val : ((Matrix.GeneralLinearGroup.scalar (Fin 2) α).det : F) = (α : F) ^ 2 := by
      simp [sq]
    simp only [detNormFactor, hdet_val, map_pow, Rat.cast_pow, abs_pow]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  have hprod : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) (z w)) ^ (-k) =
      ((Algebra.norm ℚ (α : F) : ℝ) : ℂ) ^ (-k) := by
    have hdenom : ∀ w : InfinitePlace F,
        UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) (z w) =
          ((realEmb w (α : F) : ℝ) : ℂ) := by
      intro w
      have : toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb w).toMonoidHom α) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [toGLReal, Matrix.scalar_apply]
      rw [this, UpperHalfPlane.denom_scalar]
      rfl
    let powHom : ℂ →* ℂ :=
      { toFun := (· ^ (-k)), map_one' := one_zpow _, map_mul' := fun x y ↦ mul_zpow x y (-k) }
    have hpow : ∏ w : InfinitePlace F, ((realEmb w (α : F) : ℝ) : ℂ) ^ (-k) =
        (∏ w : InfinitePlace F, ((realEmb w (α : F) : ℝ) : ℂ)) ^ (-k) :=
      (map_prod powHom (fun w : InfinitePlace F ↦ ((realEmb w (α : F) : ℝ) : ℂ)) Finset.univ).symm
    simp_rw [hdenom]
    rw [hpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm]
  rw [hdet, hprod]
  set N : ℝ := (Algebra.norm ℚ (α : F) : ℝ)
  have hN0 : N ≠ 0 := by
    simp [N, (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr α.ne_zero]
  have hlt : (0 < Algebra.norm ℚ (α : F)) ↔ 0 < N := by simp [N]
  split_ifs with h
  · have hpos : 0 < N := hlt.mp h
    rw [abs_of_pos hpos, Complex.ofReal_zpow, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hN0),
      add_neg_cancel, zpow_zero]
  · have hneg : N < 0 := lt_of_le_of_ne (not_lt.mp (hlt.not.mp h)) hN0
    rw [abs_of_neg hneg, Complex.ofReal_zpow, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_zpow,
      mul_assoc, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hN0),
      add_neg_cancel, zpow_zero, mul_one]

theorem upperRightHom_smul (x : F) (z : HilbertHalfSpace F) :
    Matrix.GeneralLinearGroup.upperRightHom x • z = addReal x z := by
  ext w
  rw [smul_apply, addReal]
  have hdet : 0 < ((toGLReal w (Matrix.GeneralLinearGroup.upperRightHom x)).det : ℝ) := by
    simp [toGLReal, Matrix.det_fin_two]
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_vadd]
  simp [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, add_comm]

theorem slash_upperRightHom (k : ℤ) (x : F) (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) :
    slash k (Matrix.GeneralLinearGroup.upperRightHom x) φ z = φ (addReal x z) := by
  rw [slash, upperRightHom_smul, automorphyFactor]
  have hdet : detNormFactor k (Matrix.GeneralLinearGroup.upperRightHom x) = 1 := by
    simp [detNormFactor]
  have hprod : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.upperRightHom x)) (z w)) ^ (-k) = 1 := by
    refine Finset.prod_eq_one fun w _ ↦ ?_
    simp [toGLReal, UpperHalfPlane.denom]
  rw [hdet, hprod, mul_one, one_mul]

theorem IsHolomorphic.slash (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {φ : HilbertHalfSpace F → ℂ} (hφ : IsHolomorphic φ) :
    IsHolomorphic (slash k γ φ) := by
  classical
  let M : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) := fun z w ↦
    UpperHalfPlane.num (toGLReal w γ) (z w) / UpperHalfPlane.denom (toGLReal w γ) (z w)
  have hdenom : ∀ z ∈ halfSpaceSet F, ∀ w : InfinitePlace F,
      UpperHalfPlane.denom (toGLReal w γ) (z w) ≠ 0 :=
    fun z hz w ↦ UpperHalfPlane.denom_ne_zero_of_im (toGLReal w γ) (hz w).ne'
  have hofC : ∀ z ∈ halfSpaceSet F, ∀ w, (UpperHalfPlane.ofComplex (z w) : ℂ) = z w :=
    fun z hz w ↦ by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
  have hcongr : Set.EqOn
      (fun z : InfinitePlace F → ℂ ↦
        HilbertModularForms.slash k γ φ fun w ↦ UpperHalfPlane.ofComplex (z w))
      (fun z : InfinitePlace F → ℂ ↦ detNormFactor k γ *
        (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k)) *
        φ (fun w ↦ UpperHalfPlane.ofComplex (M z w)))
      (halfSpaceSet F) := by
    intro z hz
    simp only [HilbertModularForms.slash, automorphyFactor]
    have hsmul : ∀ w, UpperHalfPlane.ofComplex (M z w) =
        ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w) := by
      intro w
      rw [smul_apply, UpperHalfPlane.glPos_smul_def (toGLReal_det_pos hγ w)]
      simp only [M, hofC z hz w]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos]
    simp_rw [hofC z hz, hsmul]
  refine DifferentiableOn.congr ?_ hcongr
  have hprod : ∀ s : Finset (InfinitePlace F), DifferentiableOn ℂ
      (fun z ↦ ∏ w ∈ s, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k)) (halfSpaceSet F) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert w s hws ih =>
      simp_rw [Finset.prod_insert hws]
      refine DifferentiableOn.fun_mul (fun z hz ↦ ?_) ih
      have hd : DifferentiableAt ℂ (fun c : ℂ ↦ UpperHalfPlane.denom (toGLReal w γ) c) (z w) :=
        ((differentiable_id.const_mul _).add_const _).differentiableAt
      exact ((hd.zpow (Or.inl (hdenom z hz w))).comp z
        (differentiable_apply (𝕜 := ℂ) w z)).differentiableWithinAt
  refine ((differentiableOn_const _).mul (hprod Finset.univ)).mul ?_
  have hM_maps : Set.MapsTo M (halfSpaceSet F) (halfSpaceSet F) := by
    intro z hz w
    have him : M z w = ((toGLReal w γ • UpperHalfPlane.ofComplex (z w) : UpperHalfPlane) : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ w), hofC z hz w]
    exact him ▸ (toGLReal w γ • UpperHalfPlane.ofComplex (z w)).im_pos
  have hM_diff : DifferentiableOn ℂ M (halfSpaceSet F) := by
    rw [differentiableOn_pi]
    intro w z hz
    have hdiv : DifferentiableAt ℂ (fun c : ℂ ↦
        UpperHalfPlane.num (toGLReal w γ) c / UpperHalfPlane.denom (toGLReal w γ) c) (z w) :=
      (((differentiable_id.const_mul _).add_const _).differentiableAt.div
        (((differentiable_id.const_mul _).add_const _).differentiableAt) (hdenom z hz w))
    exact (hdiv.comp z (differentiable_apply (𝕜 := ℂ) w z)).differentiableWithinAt
  exact hφ.comp hM_diff hM_maps

theorem isHolomorphic_eF (b : F) : IsHolomorphic (eF b) := by
  have hcongr : Set.EqOn
      (fun z : InfinitePlace F → ℂ ↦ eF b fun w ↦ UpperHalfPlane.ofComplex (z w))
      (fun z : InfinitePlace F → ℂ ↦ Complex.exp
        (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w b : ℂ) * z w))
      (halfSpaceSet F) := by
    intro z hz
    simp only [eF]
    congr 2
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
  refine DifferentiableOn.congr ?_ hcongr
  exact ((Differentiable.fun_sum fun w _ ↦
    (differentiable_apply w).const_mul _).const_mul _).cexp.differentiableOn

theorem tendsto_atImInfty_diagGLF_pos {α : Fˣ} (hα : NumberField.IsTotallyPositive (α : F)) :
    Tendsto (fun z : HilbertHalfSpace F ↦ diagGLF α 1 • z) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff, Filter.tendsto_pi]
  intro w
  have hpos : 0 < realEmb w (α : F) :=
    NumberField.isTotallyPositive_iff.mp hα w (IsTotallyReal.isReal w)
  have him : ∀ z : HilbertHalfSpace F,
      ((diagGLF α 1 • z) w).im = realEmb w (α : F) * (z w).im := by
    intro z
    rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq]
    have hdiag : toGLReal w (diagGLF α 1) =
        TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
    have hdet : ((toGLReal w (diagGLF α 1)).det : ℝ) = realEmb w (α : F) := by rw [hdiag]; simp
    have hden : UpperHalfPlane.denom (toGLReal w (diagGLF α 1)) (z w) = 1 := by
      rw [hdiag]; simp [UpperHalfPlane.denom]
    rw [hdet, hden, Complex.normSq_one, div_one, abs_of_pos hpos]
  simp only [Function.comp_def, him]
  have ht : Tendsto (fun z : HilbertHalfSpace F ↦ (z w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun z : HilbertHalfSpace F ↦
      fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) w
  exact ht.const_mul_atTop hpos

end TotallyReal

end Lib.HilbertModularForms
