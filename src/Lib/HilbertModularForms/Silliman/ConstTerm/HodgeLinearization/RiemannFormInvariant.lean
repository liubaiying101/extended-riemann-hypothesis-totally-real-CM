module

public import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Exact Riemann-Form Invariance from Power-Picard Preservation

1. `riemannForm_eq_of_picPow_pull`: if `j : A ⟶ A` lifts to `Φ : V →L[ℂ] V` preserving `u.lattice`
   and satisfies `K • N.picClass.pull j.left = K • N.picClass` for `K ≠ 0` (where `N` has
   `HasThetaCoords` of Riemann form `B.riemannForm`), then `Φ^* (B.riemannForm) = B.riemannForm`.
2. `riemannForm_self_I_eq_of_invariant`: the quadratic form `v ↦ B.riemannForm v (I • v)` is
   preserved by `Φ`.
3. `injective_of_riemannForm_invariant`: when `IsPosRiemann B`, any `ℂ`-linear `Φ` preserving
   `v ↦ B.riemannForm v (I • v)` is injective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  Over
open New New.LineBundle New.ThetaTori

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section RiemannFormInvariant

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
  {V ι : Type} [FinComplexSpace V]

/-- If `j : A ⟶ A` lifts along `u` to `Φ : V →L[ℂ] V` preserving `u.lattice` and satisfies
`K • N.picClass.pull j.left = K • N.picClass` for `K ≠ 0`, then `Φ` preserves `B.riemannForm`. -/
theorem riemannForm_eq_of_picPow_pull (u : Uniformisation A V) {N : LineBundle A.left ι}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (hθ : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ)
    {j : A ⟶ A} {Φ : V →L[ℂ] V}
    (hΦ_exp : ∀ z : V, u.expMap (Φ z) = u.expMap z ≫ j)
    (hΦ_lat : ∀ l ∈ u.lattice, Φ l ∈ u.lattice)
    {K : ℕ} (hK : K ≠ 0)
    (h_pic : K • N.picClass.pull j.left = K • N.picClass) :
    ∀ x y : V, B.riemannForm (Φ x) (Φ y) = B.riemannForm x y := by
  have hΦ_gen (z : V) : atGeneric u.expMap (Φ z) = atGeneric u.expMap z ≫ j.left := by
    simpa only [atGeneric_eq, Over.comp_left] using congrArg CommaMorphism.left (hΦ_exp z)
  have hθ_pull := hθ.pull Φ hΦ_gen hΦ_lat
  have hpow : ((N.pull j.left).pow K).picClass = (N.pow K).picClass := by
    rw [picClass_pow, picClass_pow, ← Pic.pull_picClass]
    exact h_pic
  obtain ⟨w, hw⟩ := picClass_eq_iff.mp hpow
  obtain ⟨h_r, -, -⟩ := (hθ_pull.pow K).riemannForm_eq_of_isFrame (hθ.pow K) hw
    u.holomorphicAt u.atGeneric_add_of_mem
  intro x y
  have h1 := congrArg (fun f : LinearMap.BilinForm ℝ V ↦ f x y) h_r
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, riemannForm_pullForm] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hK) h1

/-- If `Φ : V →L[ℂ] V` preserves `B.riemannForm`, it preserves the positive-definite quadratic form
`v ↦ B.riemannForm v (I • v)`. -/
theorem riemannForm_self_I_eq_of_invariant {B : RealComplexForm V} {Φ : V →L[ℂ] V}
    (h_riem : ∀ x y : V, B.riemannForm (Φ x) (Φ y) = B.riemannForm x y) (v : V) :
    B.riemannForm (Φ v) (Complex.I • Φ v) = B.riemannForm v (Complex.I • v) := by
  rw [← map_smul Φ Complex.I v, h_riem]

/-- Any `ℂ`-linear endomorphism preserving a positive Riemann form's quadratic form is injective. -/
theorem injective_of_riemannForm_invariant {B : RealComplexForm V} [IsPosRiemann B]
    {Φ : V →L[ℂ] V}
    (h_q : ∀ v : V, B.riemannForm (Φ v) (Complex.I • Φ v) = B.riemannForm v (Complex.I • v)) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hpos : 0 < B.riemannForm v (Complex.I • v) := IsPosRiemann.riemannForm_pos v hv0
  have hzero : B.riemannForm (Φ v) (Complex.I • Φ v) = 0 := by simp [hv]
  linarith [h_q v]

end RiemannFormInvariant

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
