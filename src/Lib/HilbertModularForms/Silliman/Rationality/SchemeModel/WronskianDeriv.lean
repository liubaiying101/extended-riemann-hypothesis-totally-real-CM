module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial Derivatives and the Ratio Wronskian on `ℍ^F` (`WronskianDeriv`)

For holomorphic `f₀, f_1, …, f_g` on `ℍ^F` (`g = [F : ℚ]`), the Jacobian of the ratio map
`x = (f_k / f₀)_k` in the coordinates `Fin g → ℂ` is `(f₀ ∂_j f_k − f_k ∂_j f₀)_{k,j} / f₀²`.

1. `finPartial j f`: the partial derivative `∂_j f` as an element of `HolomorphicHalfSpaceRing F`.
2. `ratioWronskian f₀ f_basis = det (f₀ ∂_j f_k − f_k ∂_j f₀)_{k,j}`, a holomorphic function.
3. `exists_hasFDerivAt_ratio_det`: where `f₀ ≠ 0`, the ratio map has a derivative of determinant
   `ratioWronskian / f₀^{2g}`.
4. `ratioWronskian_ne_zero_iff`: where `f₀ ≠ 0`, the Wronskian is nonzero iff the derivative of the
   ratio map is invertible; `analyticAt_ratio`: the ratio map is analytic there.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The partial derivative `∂_j f` of a holomorphic function on `ℍ^F` in the coordinates
`Fin (card (InfinitePlace F)) → ℂ`, as a function on `ℍ^F`. -/
def finPartialFun (j : Fin (Fintype.card (InfinitePlace F))) (f : HolomorphicHalfSpaceRing F)
    (τ : HilbertHalfSpace F) : ℂ :=
  fderiv ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) (finOfHalfSpace τ) (Pi.single j 1)

theorem isHolomorphic_finPartialFun (j : Fin (Fintype.card (InfinitePlace F)))
    (f : HolomorphicHalfSpaceRing F) : IsHolomorphic (finPartialFun j f) := by
  let L : (InfinitePlace F → ℂ) →L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
    ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.proj (R := ℂ) ((Fintype.equivFin (InfinitePlace F)).symm k)
  have hmaps : Set.MapsTo L (halfSpaceSet F) (halfSpaceFinSet F) := fun z hz k ↦ hz _
  have han : AnalyticOnNhd ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) (halfSpaceFinSet F) :=
    fun z hz ↦ analyticAt_comp_halfSpaceOfFin f hz
  have hd : DifferentiableOn ℂ
      (fun y ↦ fderiv ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) y (Pi.single j 1))
      (halfSpaceFinSet F) := fun y hy ↦
    ((han.fderiv y hy).differentiableAt.clm_apply
      (differentiableAt_const _)).differentiableWithinAt
  refine (hd.comp L.differentiableOn hmaps).congr fun z hz ↦ ?_
  have hL : finOfHalfSpace (fun w ↦ UpperHalfPlane.ofComplex (z w)) = L z := by
    ext k
    simp [finOfHalfSpace, L, UpperHalfPlane.ofComplex_apply_of_im_pos (hz _)]
  simp only [finPartialFun, hL, Function.comp_apply]

/-- The partial derivative `∂_j f` as an element of `HolomorphicHalfSpaceRing F`. -/
def finPartial (j : Fin (Fintype.card (InfinitePlace F))) (f : HolomorphicHalfSpaceRing F) :
    HolomorphicHalfSpaceRing F :=
  ⟨finPartialFun j f, isHolomorphic_finPartialFun j f⟩

/-- The matrix `(f₀ ∂_j f_k − f_k ∂_j f₀)_{k,j}` over `HolomorphicHalfSpaceRing F`. -/
def ratioWronskianMatrix (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F) :
    Matrix (Fin (Fintype.card (InfinitePlace F))) (Fin (Fintype.card (InfinitePlace F)))
      (HolomorphicHalfSpaceRing F) :=
  Matrix.of fun k j ↦ f₀ * finPartial j (f_basis k) - f_basis k * finPartial j f₀

/-- The Wronskian `det (f₀ ∂_j f_k − f_k ∂_j f₀)_{k,j}` of the ratio map `x = f_basis / f₀`. -/
def ratioWronskian (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F) :
    HolomorphicHalfSpaceRing F :=
  (ratioWronskianMatrix f₀ f_basis).det

theorem ratioWronskian_apply (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (τ : HilbertHalfSpace F) :
    (ratioWronskian f₀ f_basis).1 τ = Matrix.det (Matrix.of fun k j ↦
      f₀.1 τ * finPartialFun j (f_basis k) τ - (f_basis k).1 τ * finPartialFun j f₀ τ) := by
  let ev : HolomorphicHalfSpaceRing F →+* ℂ :=
    (Pi.evalRingHom (fun _ : HilbertHalfSpace F ↦ ℂ) τ).comp
      (holomorphicHalfSpaceSubalgebra F).val.toRingHom
  have h := ev.map_det (ratioWronskianMatrix f₀ f_basis)
  exact h

/-- Where `f₀ ≠ 0`, the ratio map `x = f_basis / f₀` is differentiable in the coordinates
`Fin g → ℂ`, with derivative of determinant `ratioWronskian / f₀^{2g}`. -/
theorem exists_hasFDerivAt_ratio_det (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    ∃ D₀ : (Fin (Fintype.card (InfinitePlace F)) → ℂ) →L[ℂ]
        (Fin (Fintype.card (InfinitePlace F)) → ℂ),
      HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
        D₀ (finOfHalfSpace τ) ∧
      D₀.det = (ratioWronskian f₀ f_basis).1 τ /
        (f₀.1 τ ^ 2) ^ Fintype.card (InfinitePlace F) := by
  have hz₀ : halfSpaceOfFin (finOfHalfSpace τ) = τ := halfSpaceOfFin_finOfHalfSpace τ
  have hd (f : HolomorphicHalfSpaceRing F) :
      HasFDerivAt (fun z ↦ f.1 (halfSpaceOfFin z))
        (fderiv ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) (finOfHalfSpace τ)) (finOfHalfSpace τ) :=
    (analyticAt_comp_halfSpaceOfFin f (finOfHalfSpace_mem τ)).differentiableAt.hasFDerivAt
  have hinv : HasFDerivAt (fun z ↦ (f₀.1 (halfSpaceOfFin z))⁻¹)
      (-(f₀.1 τ ^ 2)⁻¹ • fderiv ℂ (fun z ↦ f₀.1 (halfSpaceOfFin z)) (finOfHalfSpace τ))
      (finOfHalfSpace τ) := by
    have h := (hasDerivAt_inv (x := f₀.1 (halfSpaceOfFin (finOfHalfSpace τ)))
      (by rwa [hz₀])).comp_hasFDerivAt (finOfHalfSpace τ) (hd f₀)
    rw [hz₀] at h
    exact h
  let D₀ : (Fin (Fintype.card (InfinitePlace F)) → ℂ) →L[ℂ]
      (Fin (Fintype.card (InfinitePlace F)) → ℂ) := ContinuousLinearMap.pi fun k ↦
    (f_basis k).1 τ • (-(f₀.1 τ ^ 2)⁻¹ •
        fderiv ℂ (fun z ↦ f₀.1 (halfSpaceOfFin z)) (finOfHalfSpace τ)) +
      (f₀.1 τ)⁻¹ • fderiv ℂ (fun z ↦ (f_basis k).1 (halfSpaceOfFin z)) (finOfHalfSpace τ)
  refine ⟨D₀, hasFDerivAt_pi.mpr fun k ↦ ?_, ?_⟩
  · have h := (hd (f_basis k)).mul hinv
    simp only [hz₀] at h
    exact h
  · have hmat : LinearMap.toMatrix' (D₀ : (Fin (Fintype.card (InfinitePlace F)) → ℂ) →ₗ[ℂ]
        (Fin (Fintype.card (InfinitePlace F)) → ℂ)) = (f₀.1 τ ^ 2)⁻¹ • (Matrix.of fun k j ↦
          f₀.1 τ * finPartialFun j (f_basis k) τ - (f_basis k).1 τ * finPartialFun j f₀ τ) := by
      ext k j
      rw [LinearMap.toMatrix'_apply]
      simp only [D₀, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_pi',
        _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.of_apply, finPartialFun]
      field_simp
      ring
    rw [ratioWronskian_apply, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hmat,
      Matrix.det_smul, Fintype.card_fin, inv_pow, div_eq_inv_mul]

/-- Where `f₀ ≠ 0`, the ratio map `x = f_basis / f₀` is analytic in the coordinates `Fin g → ℂ`. -/
theorem analyticAt_ratio (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
      (finOfHalfSpace τ) :=
  analyticAt_pi_iff.mpr fun k ↦
    (analyticAt_comp_halfSpaceOfFin (f_basis k) (finOfHalfSpace_mem τ)).div
      (analyticAt_comp_halfSpaceOfFin f₀ (finOfHalfSpace_mem τ))
      (by rwa [halfSpaceOfFin_finOfHalfSpace])

/-- **Wronskian criterion:** where `f₀ ≠ 0`, the ratio Wronskian is nonzero iff the ratio map
`x = f_basis / f₀` has an invertible derivative in the coordinates `Fin g → ℂ`. -/
theorem ratioWronskian_ne_zero_iff (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    {τ : HilbertHalfSpace F} (hτ : f₀.1 τ ≠ 0) :
    (ratioWronskian f₀ f_basis).1 τ ≠ 0 ↔
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ) := by
  obtain ⟨D₀, hD₀, hdet⟩ := exists_hasFDerivAt_ratio_det f₀ f_basis hτ
  have hiff : (ratioWronskian f₀ f_basis).1 τ ≠ 0 ↔ D₀.det ≠ 0 := by
    rw [hdet, div_ne_zero_iff]
    exact ⟨fun h ↦ ⟨h, pow_ne_zero _ (pow_ne_zero _ hτ)⟩, fun h ↦ h.1⟩
  rw [hiff]
  refine ⟨fun h ↦ ⟨D₀.toContinuousLinearEquivOfDetNeZero h, ?_⟩, ?_⟩
  · rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  · rintro ⟨D, hD⟩
    have hDD : (D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) →L[ℂ]
        (Fin (Fintype.card (InfinitePlace F)) → ℂ)) = D₀ := hD.unique hD₀
    rw [← hDD]
    exact (LinearEquiv.isUnit_det' D.toLinearEquiv).ne_zero

end Lib.HilbertModularForms.Silliman.Rationality
