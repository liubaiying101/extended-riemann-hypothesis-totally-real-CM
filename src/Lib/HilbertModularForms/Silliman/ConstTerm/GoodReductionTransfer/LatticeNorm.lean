module

public import Lib.Shimura.GoodReduction.TorsionSizes
import Mathlib.Tactic.Lemma

/-!
# Transfer of the Multiplicative Sup Norm Between Lattices

The analytic good-reduction condition `New.ThetaTori.HasMultiplicativeNorm v L` depends on the
lattice `L` only through its torsion points, its Appell–Humbert data and its theta spaces. We prove:

1. `hasMultiplicativeNorm_of_le`: if `L' ≤ L` and `L / L'` is torsion, then
   `HasMultiplicativeNorm v L' → HasMultiplicativeNorm v L` (restriction of ample data and theta
   functions from `L` to `L'`, with the same torsion points);
2. `hasMultiplicativeNorm_of_continuousLinearEquiv`: transport along a `ℂ`-linear homeomorphism
   `T : V ≃L[ℂ] V'` with `x ∈ L ↔ T x ∈ L'` (pullback of forms, multipliers and theta functions);
   `hasMultiplicativeNorm_map` is the `Submodule.map` form.
-/

@[expose] public section

noncomputable section

open Complex New New.ThetaTori
open scoped NNReal

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']

/-- Membership in `torsionPoints L`: some nonzero natural multiple lies in `L`. -/
lemma mem_torsionPoints_iff' {L : Submodule ℤ V} {x : V} :
    x ∈ torsionPoints L ↔ ∃ n ≠ (0 : ℕ), n • x ∈ L :=
  Submodule.mem_torsionPoints_iff

/-! ### Restriction to a sublattice of finite index -/

/-- Ample type data on `L` restrict to ample type data on a sublattice `L' ≤ L`. -/
lemma isAmpleType_of_le {L L' : Submodule ℤ V} (hle : L' ≤ L) {B : RealComplexForm V}
    {χ : V → ℂ} (h : IsAmpleType (L := L) B χ) : IsAmpleType (L := L') B χ :=
  ⟨⟨h.isAppellHumbert.re_symm, fun l hl ↦ h.isAppellHumbert.norm_eq_one l (hle hl),
    fun l hl m hm ↦ h.isAppellHumbert.semicharacter l (hle hl) m (hle hm)⟩, h.isPosRiemann,
    let ⟨n, hn, h'⟩ := h.finite_order; ⟨n, hn, fun l hl ↦ h' l (hle hl)⟩⟩

/-- Theta functions for `L` are theta functions for any sublattice `L' ≤ L`. -/
lemma mem_thetaSpace_of_le {L L' : Submodule ℤ V} (hle : L' ≤ L) {B : RealComplexForm V}
    {χ f : V → ℂ} (hf : f ∈ RealComplexForm.thetaSpace (L := L) χ B) :
    f ∈ RealComplexForm.thetaSpace (L := L') χ B :=
  ⟨hf.1, fun l hl z ↦ hf.2 l (hle hl) z⟩

/-- If `L' ≤ L` and `L / L'` is torsion, the multiplicative-norm property passes from `L'` to
`L`. -/
theorem hasMultiplicativeNorm_of_le {v : Valuation ℂ ℝ≥0} {L L' : Submodule ℤ V} (hle : L' ≤ L)
    (hfin : ∀ l ∈ L, ∃ n ≠ (0 : ℕ), n • l ∈ L') (h : HasMultiplicativeNorm v L') :
    HasMultiplicativeNorm v L := by
  have htor : ∀ x : V, x ∈ torsionPoints L' ↔ x ∈ torsionPoints L := by
    intro x
    simp only [mem_torsionPoints_iff']
    refine ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hle hx⟩, fun ⟨n, hn, hx⟩ ↦ ?_⟩
    obtain ⟨m, hm, hmx⟩ := hfin _ hx
    exact ⟨m * n, mul_ne_zero hm hn, by rwa [mul_smul]⟩
  let e : torsionPoints L' ≃ torsionPoints L := Equiv.subtypeEquivRight htor
  have key : ∀ g : torsionPoints L → ℝ≥0, iSup (g ∘ e) = iSup g := fun g ↦ e.iSup_comp
  have hsz : ∀ (B : LatticeForm L) (φ : torsionPoints L → ℝ≥0), φ ∈ B.sizes v →
      φ ∘ e ∈ LatticeForm.sizes (L := L') v B := by
    rintro B _ ⟨hamp, hf⟩
    exact LatticeForm.IsSize.of_mem_thetaSpace (L := L') (isAmpleType_of_le hle hamp)
      (mem_thetaSpace_of_le hle hf)
  intro B C φ ψ hφ hψ
  have := h (hsz B φ hφ) (hsz C ψ hψ)
  rw [← key φ, ← key ψ, ← key (φ * ψ)]
  exact this

/-! ### Transport along a linear isomorphism -/

section Transport

variable (T : V ≃L[ℂ] V') {L : Submodule ℤ V} {L' : Submodule ℤ V'}

/-- Ample type data on `L'` pull back along `T` to ample type data on `L`. -/
lemma isAmpleType_pullForm (hL : ∀ x, x ∈ L ↔ T x ∈ L') {B : RealComplexForm V'}
    {χ : V' → ℂ} (h : IsAmpleType (L := L') B χ) :
    IsAmpleType (L := L) (B.pullForm (T : V →L[ℂ] V')) (χ ∘ T) := by
  refine ⟨⟨fun u w ↦ ?_, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩, ⟨fun u hu ↦ ?_⟩, ?_⟩
  · simpa [RealComplexForm.pullForm_apply_apply] using h.isAppellHumbert.re_symm (T u) (T w)
  · exact h.isAppellHumbert.norm_eq_one _ ((hL l).1 hl)
  · simp only [Function.comp_apply, map_add, riemannForm_pullForm]
    exact h.isAppellHumbert.semicharacter _ ((hL l).1 hl) _ ((hL m).1 hm)
  · rw [riemannForm_pullForm]
    simpa using h.isPosRiemann.riemannForm_pos (T u) (by simpa using hu)
  · obtain ⟨n, hn, h'⟩ := h.finite_order
    exact ⟨n, hn, fun l hl ↦ h' _ ((hL l).1 hl)⟩

/-- Theta functions for `L'` pull back along `T` to theta functions for `L`. -/
lemma comp_mem_thetaSpace (hL : ∀ x, x ∈ L ↔ T x ∈ L') {B : RealComplexForm V'}
    {χ f : V' → ℂ} (hf : f ∈ RealComplexForm.thetaSpace (L := L') χ B) :
    f ∘ T ∈ RealComplexForm.thetaSpace (L := L) (χ ∘ T) (B.pullForm (T : V →L[ℂ] V')) := by
  refine ⟨hf.1.comp T.differentiable, fun l hl z ↦ ?_⟩
  simp only [Function.comp_apply, map_add, RealComplexForm.pullForm_apply_apply,
    ContinuousLinearEquiv.coe_coe]
  exact hf.2 _ ((hL l).1 hl) _

/-- The torsion points of `L` correspond to those of `L'` under `T`. -/
lemma mem_torsionPoints_iff_of_equiv (hL : ∀ x, x ∈ L ↔ T x ∈ L') (x : V) :
    x ∈ torsionPoints L ↔ T x ∈ torsionPoints L' := by
  simp only [mem_torsionPoints_iff', hL, map_nsmul]

/-- Transport of the multiplicative-norm property along a `ℂ`-linear homeomorphism `T` carrying
`L` onto `L'`. -/
theorem hasMultiplicativeNorm_of_continuousLinearEquiv {v : Valuation ℂ ℝ≥0}
    (hL : ∀ x, x ∈ L ↔ T x ∈ L') (h : HasMultiplicativeNorm v L) :
    HasMultiplicativeNorm v L' := by
  let e : torsionPoints L ≃ torsionPoints L' :=
    Equiv.subtypeEquiv T.toEquiv (mem_torsionPoints_iff_of_equiv T hL)
  have key : ∀ g : torsionPoints L' → ℝ≥0, iSup (g ∘ e) = iSup g := fun g ↦ e.iSup_comp
  have hsz : ∀ (B : LatticeForm L') (φ : torsionPoints L' → ℝ≥0), φ ∈ B.sizes v →
      φ ∘ e ∈ LatticeForm.sizes (L := L) v (B.pullForm (T : V →L[ℂ] V')) := by
    rintro B _ (@⟨χ, f, hamp, hf⟩)
    have hsize : LatticeForm.sizeAt (L := L) v (B.pullForm (T : V →L[ℂ] V')) (f ∘ T) =
        LatticeForm.sizeAt (L := L') v B f ∘ e := by
      funext x
      simp [LatticeForm.sizeAt, thetaShift_apply_apply, RealComplexForm.pullForm_apply_apply, e]
    rw [← hsize]
    exact LatticeForm.IsSize.of_mem_thetaSpace (L := L) (isAmpleType_pullForm T hL hamp)
      (comp_mem_thetaSpace T hL hf)
  intro B C φ ψ hφ hψ
  have := h (hsz B φ hφ) (hsz C ψ hψ)
  rw [← key φ, ← key ψ, ← key (φ * ψ)]
  exact this

/-- `Submodule.map` form of `hasMultiplicativeNorm_of_continuousLinearEquiv`. -/
theorem hasMultiplicativeNorm_map {v : Valuation ℂ ℝ≥0} (h : HasMultiplicativeNorm v L) :
    HasMultiplicativeNorm v
      (L.map ((T : V →L[ℂ] V').toLinearMap.restrictScalars ℤ)) := by
  refine hasMultiplicativeNorm_of_continuousLinearEquiv T (fun x ↦ ?_) h
  simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ T.injective hyx ▸ hy⟩

end Transport

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
