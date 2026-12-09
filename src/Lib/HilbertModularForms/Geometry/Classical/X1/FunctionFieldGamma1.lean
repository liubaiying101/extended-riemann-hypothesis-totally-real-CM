module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Pointed
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues

/-!
# Tate Normal Form Coordinates and Fricke Identity on `X₁(N)`

Constructs the meromorphic functions on `X(N)` corresponding to the Tate normal form
coordinates `(a, b, Δ⁻¹)` of `(E_τ, 1/N)`, proves they lie in `𝒪(Y(N))`, and proves
the exact polynomial identities expressing `j` and `f_{![0, 1]}` in `(a, b, Δ⁻¹)`.
-/

@[expose] public section

noncomputable section

open Asymptotics CongruenceSubgroup Filter MulOpposite OnePoint PeriodPair UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped Manifold Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-! ### 1. Weight-zero weak form combinators -/
section WeakFormDiv

private lemma slash_div_zero {k : ℤ} (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun τ ↦ f τ / g τ) ∣[(0 : ℤ)] γ = fun τ ↦ (f ∣[k] γ) τ / (g ∣[k] γ) τ := by
  ext τ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero γ τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply]
  change (f (γ • τ) / g (γ • τ)) * _ = (f (γ • τ) * _) / (g (γ • τ) * _)
  simp only [neg_zero, zpow_zero, mul_one]
  field_simp [zpow_ne_zero (-k) hd]

private lemma slash_inv_zero (u : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun τ ↦ (u τ)⁻¹) ∣[(0 : ℤ)] γ = fun τ ↦ ((u ∣[(0 : ℤ)] γ) τ)⁻¹ := by
  ext τ; simp [ModularForm.SL_slash_apply]

/-- Quotient of two weak forms of equal weight with nonvanishing denominator is a weight-0 weak form. -/
theorem isWeakForm_zero_div {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hg : IsWeakForm Γ k g) (hg0 : ∀ τ : ℍ, g τ ≠ 0) :
    IsWeakForm Γ 0 (fun τ ↦ f τ / g τ) := by
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr ⟨hf.mdifferentiable.div hg.mdifferentiable hg0,
    fun γ hγ ↦ ?_, fun g' ↦ ⟨Γ.strictLevel, Γ.strictLevel_pos, ?_, ?_⟩⟩
  · rw [slash_div_zero (k := k), hf.slash_eq γ hγ, hg.slash_eq γ hγ]
  · exact periodic_slash_comp_ofComplex (fun γ hγ ↦ by rw [slash_div_zero (k := k), hf.slash_eq γ hγ, hg.slash_eq γ hγ]) g'
  · rw [slash_div_zero (k := k)]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_div (hf.meromorphicAt_cuspFunction_slash g') (hg.meromorphicAt_cuspFunction_slash g')

/-- Inverse of a nonvanishing weight-0 weak form is a weight-0 weak form. -/
theorem isWeakForm_zero_inv {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {u : ℍ → ℂ}
    (hu : IsWeakForm Γ 0 u) (hu0 : ∀ τ : ℍ, u τ ≠ 0) :
    IsWeakForm Γ 0 (fun τ ↦ (u τ)⁻¹) := by
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr ⟨hu.mdifferentiable.inv hu0,
    fun γ hγ ↦ ?_, fun g' ↦ ⟨Γ.strictLevel, Γ.strictLevel_pos, ?_, ?_⟩⟩
  · rw [slash_inv_zero, hu.slash_eq γ hγ]
  · exact periodic_slash_comp_ofComplex (fun γ hγ ↦ by rw [slash_inv_zero, hu.slash_eq γ hγ]) g'
  · rw [slash_inv_zero]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_inv (hu.meromorphicAt_cuspFunction_slash g')

private lemma isWeakForm_constMul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (c : ℂ) (hf : IsWeakForm Γ k f) :
    IsWeakForm Γ k (fun τ ↦ c * f τ) := by
  convert (isWeakForm_const c).mul hf using 1; rw [zero_add]

end WeakFormDiv

/-! ### 2. Tate normal form coordinates on `X(N)` and `𝒪(Y(N))` -/
section TateWeakForms
variable {N : ℕ} [NeZero N]

private lemma isWeakForm_one_div_x (hN : 2 ≤ N) :
    IsWeakForm (Gamma N) 2 (fun z ↦ ℘[z.periodPair] (1 / N)) := by
  have hwf := ModularFormClass.isWeakForm (Γ := Gamma N) (EisensteinSeries.weightedG2MF (Pi.single (![0, 1] : Fin 2 → ZMod N) (1 : ℂ)))
  have hfun : (fun z : ℍ ↦ ℘[z.periodPair] (1 / N)) = fun z ↦ (N : ℂ) ^ 2 * EisensteinSeries.weightedG2MF (Pi.single (![0, 1] : Fin 2 → ZMod N) (1 : ℂ)) z := by
    ext z; rw [EisensteinSeries.coe_weightedG2MF, EisensteinSeries.weightedG2_single_apply]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hv0 : ((![0, 1] : Fin 2 → ZMod N) 0).val = 0 := by simp [ZMod.val_zero]
    have hv1 : ((![0, 1] : Fin 2 → ZMod N) 1).val = 1 := by have : Fact (1 < N) := ⟨by omega⟩; simp [ZMod.val_one]
    rw [hv0, hv1]; simp only [Nat.cast_zero, zero_mul, Nat.cast_one, zero_add, one_div]; field_simp [hN0]
  rw [hfun]; exact isWeakForm_constMul _ hwf

private lemma isWeakForm_one_div_y :
    IsWeakForm (Gamma N) 3 (fun z ↦ ℘'[z.periodPair] (1 / N)) := by
  have hwf := ModularFormClass.isWeakForm (Γ := Gamma N) (EisensteinSeries.weightedEisensteinSeriesMF (Pi.single (![0, 1] : Fin 2 → ZMod N) (1 : ℂ)) (le_refl 3))
  have hfun : (fun z : ℍ ↦ ℘'[z.periodPair] (1 / N)) = fun z ↦ (-2 * (N : ℂ) ^ 3) * EisensteinSeries.weightedEisensteinSeriesMF (Pi.single (![0, 1] : Fin 2 → ZMod N) (1 : ℂ)) (le_refl 3) z := by
    ext z; rw [EisensteinSeries.coe_weightedEisensteinSeriesMF]
    have hdv := EisensteinSeries.derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries (N := N) (![0, 1] : Fin 2 → ℤ) z
    have hcast : (Int.cast ∘ (![0, 1] : Fin 2 → ℤ) : Fin 2 → ZMod N) = (![0, 1] : Fin 2 → ZMod N) := by ext i; fin_cases i <;> simp
    rw [hcast] at hdv; simpa [Nat.cast_ofNat] using hdv
  rw [hfun]; exact isWeakForm_constMul _ hwf

private lemma isWeakForm_g₂ : IsWeakForm (Gamma N) 4 (fun z ↦ z.periodPair.g₂) := by
  have hle : (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤ (Matrix.SpecialLinearGroup.mapGL ℝ).range := Subgroup.map_le_range _ _
  have hwf := ModularFormClass.isWeakForm (Γ := Gamma N) (_root_.ModularForm.restrict hle _root_.ModularForm.E₄)
  have hfun : (fun z : ℍ ↦ z.periodPair.g₂) = fun z ↦ (4 * π ^ 4 / 3 : ℂ) * (_root_.ModularForm.restrict hle _root_.ModularForm.E₄) z := by
    ext z; rw [_root_.ModularForm.coe_restrict]; exact g₂_periodPair z
  rw [hfun]; exact isWeakForm_constMul _ hwf

private lemma isWeakForm_g₃ : IsWeakForm (Gamma N) 6 (fun z ↦ z.periodPair.g₃) := by
  have hle : (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤ (Matrix.SpecialLinearGroup.mapGL ℝ).range := Subgroup.map_le_range _ _
  have hwf := ModularFormClass.isWeakForm (Γ := Gamma N) (_root_.ModularForm.restrict hle _root_.ModularForm.E₆)
  have hfun : (fun z : ℍ ↦ z.periodPair.g₃) = fun z ↦ (8 * π ^ 6 / 27 : ℂ) * (_root_.ModularForm.restrict hle _root_.ModularForm.E₆) z := by
    ext z; rw [_root_.ModularForm.coe_restrict]; exact g₃_periodPair z
  rw [hfun]; exact isWeakForm_constMul _ hwf

private lemma isWeakForm_eval_Ψ₃ (hN : 2 ≤ N) :
    IsWeakForm (Gamma N) 8 (fun z ↦ z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N))) := by
  have hx := isWeakForm_one_div_x (N := N) hN; have hg₂ := isWeakForm_g₂ (N := N); have hg₃ := isWeakForm_g₃ (N := N)
  have hfun : (fun z : ℍ ↦ z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N))) =
      fun z ↦ 3 * (℘[z.periodPair] (1 / N)) ^ 4 - (3 / 2 : ℂ) * z.periodPair.g₂ * (℘[z.periodPair] (1 / N)) ^ 2 -
        3 * z.periodPair.g₃ * ℘[z.periodPair] (1 / N) - (1 / 16 : ℂ) * z.periodPair.g₂ ^ 2 := by
    ext z; simp [WeierstrassCurve.eval_Ψ₃]; ring
  rw [hfun]
  exact (((isWeakForm_constMul 3 (hx.pow 4)).sub ((isWeakForm_constMul (3 / 2) hg₂).mul (hx.pow 2))).sub
    ((isWeakForm_constMul 3 hg₃).mul hx)).sub (isWeakForm_constMul (1 / 16) (hg₂.pow 2))

/-- First Tate normal form coordinate `a(τ)` as a weight-0 weak form on `Γ(N)` for `N ≥ 4`. -/
theorem isWeakForm_tateA (hN : 4 ≤ N) :
    IsWeakForm (Gamma N) 0 (fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1) := by
  have hQ := isWeakForm_eval_Ψ₃ (N := N) (by omega); have hx := isWeakForm_one_div_x (N := N) (by omega)
  have hg₂ := isWeakForm_g₂ (N := N); have hy := isWeakForm_one_div_y (N := N)
  have hnum : IsWeakForm (Gamma N) 12 (fun z ↦ 2 * z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N)) *
      (3 * ℘[z.periodPair] (1 / N) ^ 2 - (1 / 4 : ℂ) * z.periodPair.g₂)) :=
    (isWeakForm_constMul 2 hQ).mul ((isWeakForm_constMul 3 (hx.pow 2)).sub (isWeakForm_constMul (1 / 4) hg₂))
  have hden : IsWeakForm (Gamma N) 12 (fun z ↦ (℘'[z.periodPair] (1 / N)) ^ 4) := by convert hy.pow 4 using 1; norm_num
  have hfun : (fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1) =
      fun z ↦ (2 * z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N)) *
        (3 * ℘[z.periodPair] (1 / N) ^ 2 - (1 / 4 : ℂ) * z.periodPair.g₂)) / (℘'[z.periodPair] (1 / N)) ^ 4 := by
    ext z; rw [tateNormalFormCoeffs_pointedWeierstrassCurve]; ring
  rw [hfun]; exact isWeakForm_zero_div hnum hden fun z ↦ pow_ne_zero 4 (derivWeierstrassP_periodPair_one_div_ne_zero (by omega) z)

/-- Second Tate normal form coordinate `b(τ)` as a weight-0 weak form on `Γ(N)` for `N ≥ 4`. -/
theorem isWeakForm_tateB (hN : 4 ≤ N) :
    IsWeakForm (Gamma N) 0 (fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2) := by
  have hQ := isWeakForm_eval_Ψ₃ (N := N) (by omega); have hy := isWeakForm_one_div_y (N := N)
  have hnum : IsWeakForm (Gamma N) 24 (fun z ↦ (z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N))) ^ 3) := by
    convert hQ.pow 3 using 1; norm_num
  have hden : IsWeakForm (Gamma N) 24 (fun z ↦ (℘'[z.periodPair] (1 / N)) ^ 8) := by convert hy.pow 8 using 1; norm_num
  have hfun : (fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2) =
      fun z ↦ (z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N))) ^ 3 / (℘'[z.periodPair] (1 / N)) ^ 8 := by
    ext z; rw [tateNormalFormCoeffs_pointedWeierstrassCurve]
  rw [hfun]; exact isWeakForm_zero_div hnum hden fun z ↦ pow_ne_zero 8 (derivWeierstrassP_periodPair_one_div_ne_zero (by omega) z)

/-- Discriminant inverse `Δ(a(τ), b(τ))⁻¹` as a weight-0 weak form on `Γ(N)` for `N ≥ 4`. -/
theorem isWeakForm_tateΔInv (hN : 4 ≤ N) :
    IsWeakForm (Gamma N) 0 (fun z : ℍ ↦
      (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ⁻¹) := by
  have ha := isWeakForm_tateA (N := N) hN; have hb := isWeakForm_tateB (N := N) hN
  have hΔ : IsWeakForm (Gamma N) 0 (fun z : ℍ ↦
      (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ) := by
    have heq : (fun z : ℍ ↦ (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
          (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ) =
        fun z ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 ^ 3 *
          ((z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 ^ 3 - (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 ^ 4 -
           8 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 ^ 2 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 +
           36 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 -
           16 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 ^ 2 - 27 * (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2) := by
      ext z; simp [WeierstrassCurve.tateNormalForm_Δ]
    rw [heq]
    exact (hb.pow 3).mul ((((((ha.pow 3).sub (ha.pow 4)).sub ((isWeakForm_constMul 8 (ha.pow 2)).mul hb)).add
      ((isWeakForm_constMul 36 ha).mul hb)).sub (isWeakForm_constMul 16 (hb.pow 2))).sub (isWeakForm_constMul 27 hb))
  refine isWeakForm_zero_inv hΔ fun z ↦ ?_
  exact (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)).ne_zero

def tateAMero (hN : 4 ≤ N) : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (isWeakForm_tateA (N := N) hN).meromorphicFunction

def tateBMero (hN : 4 ≤ N) : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (isWeakForm_tateB (N := N) hN).meromorphicFunction

def tateΔInvMero (hN : 4 ≤ N) : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (isWeakForm_tateΔInv (N := N) hN).meromorphicFunction

lemma tateAMero_mem_holo (hN : 4 ≤ N) :
    tateAMero (N := N) hN ∈ holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range]; intro p; induction p using Quotient.inductionOn with
  | h τ => rw [tateAMero, IsWeakForm.meromorphicFunction_ofQuotient_mk]; exact OnePoint.coe_ne_infty _

lemma tateBMero_mem_holo (hN : 4 ≤ N) :
    tateBMero (N := N) hN ∈ holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range]; intro p; induction p using Quotient.inductionOn with
  | h τ => rw [tateBMero, IsWeakForm.meromorphicFunction_ofQuotient_mk]; exact OnePoint.coe_ne_infty _

lemma tateΔInvMero_mem_holo (hN : 4 ≤ N) :
    tateΔInvMero (N := N) hN ∈ holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range]; intro p; induction p using Quotient.inductionOn with
  | h τ => rw [tateΔInvMero, IsWeakForm.meromorphicFunction_ofQuotient_mk]; exact OnePoint.coe_ne_infty _

end TateWeakForms

/-! ### 3. Exact Fricke and `j` formulas in `(a, b, Δ⁻¹)` -/
section FrickeIdentity
variable {N : ℕ} [NeZero N]

private lemma exists_tateNormalForm_variableChange_periodPair (hN : 4 ≤ N) (z : ℍ) :
    ∃ C : WeierstrassCurve.VariableChange ℂ, C.r = ℘[z.periodPair] (1 / N) ∧
      C • z.periodPair.weierstrassCurve = WeierstrassCurve.tateNormalForm
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
  have hord : addOrderOf (z.periodPair.weierstrassPoint (1 / N)) = N := UpperHalfPlane.addOrderOf_weierstrassPoint_one_div (N := N) z
  have h3 : 3 • z.periodPair.weierstrassPoint (1 / N) ≠ 0 := fun h0 ↦ by
    have := addOrderOf_dvd_of_nsmul_eq_zero h0; rw [hord] at this; exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hnotMem : (1 / N : ℂ) ∉ z.periodPair.lattice := fun hm ↦ by
    have hpt := z.periodPair.weierstrassPoint_of_mem hm; rw [hpt, nsmul_zero] at h3; exact h3 rfl
  set x := ℘[z.periodPair] (1 / N); set y := ℘'[z.periodPair] (1 / N) / 2; set E := z.periodPair.weierstrassCurve
  have hns : E.toAffine.Nonsingular x y := z.periodPair.nonsingular_weierstrassP hnotMem
  have hpt : z.periodPair.weierstrassPoint (1 / N) = .some x y hns := z.periodPair.weierstrassPoint_of_notMem hnotMem
  have h2y0 : 2 * y ≠ 0 := by rw [show 2 * y = ℘'[z.periodPair] (1 / N) by ring]; exact derivWeierstrassP_periodPair_one_div_ne_zero (by omega) z
  have hψ₂ : IsUnit (E.ψ₂.evalEval x y) := by rw [WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF]; exact h2y0.isUnit
  have hΨ₃_ne : E.Ψ₃.eval x ≠ 0 := by rw [hpt] at h3; exact (WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero E hns).not.mpr h3
  have hΨ₃ : IsUnit (E.Ψ₃.eval x) := hΨ₃_ne.isUnit
  refine ⟨E.toTateNormalForm hψ₂ hΨ₃, WeierstrassCurve.toTateNormalForm_r hψ₂ hΨ₃, ?_⟩
  rw [E.toTateNormalForm_smul hψ₂ hΨ₃ hns.1, tateNormalFormCoeffs_pointedWeierstrassCurve]
  have h2 : E.ψ₂.evalEval x y = ℘'[z.periodPair] (1 / N) := by rw [WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF]; ring
  congr 1 <;> simp [E, WeierstrassCurve.a₁_of_isCharNeTwoNF, x, y, Units.val_inv_eq_inv_val] <;> ring

/-- **Fricke-to-Tate identity**: `f_{![0, 1]}(τ) = -(b₂ c₄ c₆) / (12 N² Δ)` on `(a(τ), b(τ))`. -/
theorem frickeFunction_zero_one_eq_tateNormalForm (hN : 4 ≤ N) (z : ℍ) :
    frickeFunction (![0, 1] : Fin 2 → ZMod N) z =
      let W := WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2;
      -(W.b₂ * W.c₄ * W.c₆) / (12 * (N : ℂ) ^ 2 * W.Δ) := by
  let x := ℘[z.periodPair] (1 / N); let E := z.periodPair.weierstrassCurve
  obtain ⟨C, hCr, hCW⟩ := exists_tateNormalForm_variableChange_periodPair hN z
  have hb₂ : (C • E).b₂ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 2 * (12 * x) := by
    rw [WeierstrassCurve.variableChange_b₂, hCr]; simp [WeierstrassCurve.b₂, E, x]
  have hc₄ : (C • E).c₄ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 4 * E.c₄ := by rw [WeierstrassCurve.variableChange_c₄]
  have hc₆ : (C • E).c₆ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 6 * E.c₆ := by rw [WeierstrassCurve.variableChange_c₆]
  have hΔ : (C • E).Δ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 12 * E.Δ := by rw [WeierstrassCurve.variableChange_Δ]
  have hEc₄ : E.c₄ = (2 * π : ℂ) ^ 4 * _root_.ModularForm.E₄ z := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E, PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₄, g₂_periodPair]; ring
  have hEc₆ : E.c₆ = (2 * π : ℂ) ^ 6 * _root_.ModularForm.E₆ z := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, E,
      PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃,
      PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆, g₃_periodPair]
    ring
  have hEΔ : E.Δ = (2 * π : ℂ) ^ 12 * _root_.ModularForm.discriminant z := weierstrassCurve_Δ_periodPair z
  have hu0 : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΔ0 : _root_.ModularForm.discriminant z ≠ 0 := _root_.ModularForm.discriminant_ne_zero z
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  dsimp only; rw [← hCW, hb₂, hc₄, hc₆, hΔ, hEc₄, hEc₆, hEΔ, frickeFunction_def, EisensteinSeries.weightedG2_single_apply]
  have hv0 : ((![0, 1] : Fin 2 → ZMod N) 0).val = 0 := by simp [ZMod.val_zero]
  have hv1 : ((![0, 1] : Fin 2 → ZMod N) 1).val = 1 := by have : Fact (1 < N) := ⟨by omega⟩; simp [ZMod.val_one]
  have hi2 : (2 * π * Complex.I) ^ 2 = -((2 * π : ℂ) ^ 2) := by rw [mul_pow, mul_pow, Complex.I_sq]; ring
  rw [hv0, hv1]; simp only [Nat.cast_zero, zero_mul, Nat.cast_one, zero_add, one_div]; rw [hi2]; field_simp; rfl

/-- `j(τ)` equals `c₄³ / Δ` on the Tate normal form `(a(τ), b(τ))`. -/
theorem j_eq_tateNormalForm (hN : 4 ≤ N) (z : ℍ) :
    TauCeti.ModularForm.j z =
      let W := WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2
      W.c₄ ^ 3 / W.Δ := by
  obtain ⟨C, -, hCW⟩ := exists_tateNormalForm_variableChange_periodPair hN z
  dsimp only; rw [← hCW, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ, ← weierstrassCurve_j_periodPair z, WeierstrassCurve.j_eq]
  have hu0 : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _; have hΔ0 : z.periodPair.weierstrassCurve.Δ ≠ 0 := z.periodPair.weierstrassCurve_Δ_ne_zero
  field_simp

/-- Evaluation of a function holomorphic on `Y(N)` at `z : ℍ` as a `ℂ`-algebra homomorphism. -/
def holoEval {N : ℕ} (z : ℍ) :
    holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) →ₐ[ℂ] ℂ where
  toFun f := f.1.finitePart (ofQuotient (Quotient.mk _ z))
  map_one' := finitePart_of_eq_coe (by simp)
  map_mul' f g := by
    have hf : f.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp f.2 _ ⟨_, rfl⟩
    have hg : g.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp g.2 _ ⟨_, rfl⟩
    exact finitePart_of_eq_coe (by rw [Subalgebra.coe_mul, mul_apply hf hg])
  map_zero' := finitePart_of_eq_coe (by simp)
  map_add' f g := by
    have hf : f.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp f.2 _ ⟨_, rfl⟩
    have hg : g.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp g.2 _ ⟨_, rfl⟩
    exact finitePart_of_eq_coe (by rw [Subalgebra.coe_add, add_apply hf hg])
  commutes' c := finitePart_of_eq_coe (by simp)

lemma holoEval_tateA (hN : 4 ≤ N) (z : ℍ) :
    holoEval z ⟨tateAMero hN, tateAMero_mem_holo hN⟩ = (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 := by
  change (tateAMero hN).finitePart _ = _; rw [tateAMero, IsWeakForm.finitePart_meromorphicFunction_ofQuotient_mk]

lemma holoEval_tateB (hN : 4 ≤ N) (z : ℍ) :
    holoEval z ⟨tateBMero hN, tateBMero_mem_holo hN⟩ = (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
  change (tateBMero hN).finitePart _ = _; rw [tateBMero, IsWeakForm.finitePart_meromorphicFunction_ofQuotient_mk]

lemma holoEval_tateΔInv (hN : 4 ≤ N) (z : ℍ) :
    holoEval z ⟨tateΔInvMero hN, tateΔInvMero_mem_holo hN⟩ =
      (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ⁻¹ := by
  change (tateΔInvMero hN).finitePart _ = _; rw [tateΔInvMero, IsWeakForm.finitePart_meromorphicFunction_ofQuotient_mk]

omit [NeZero N] in
lemma eq_of_holoEval_eq {f g : holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R)))}
    (h : ∀ z : ℍ, holoEval z f = holoEval z g) : f = g := by
  ext1; refine meromorphicFunction_ext fun z ↦ ?_
  have hf : f.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp f.2 _ ⟨_, rfl⟩
  have hg : g.1 (ofQuotient (Quotient.mk _ z)) ≠ ∞ := mem_holomorphicSubalgebra.mp g.2 _ ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := ne_infty_iff_exists.mp hf; obtain ⟨b, hb⟩ := ne_infty_iff_exists.mp hg
  have hz := h z
  change f.1.finitePart (ofQuotient (Quotient.mk _ z)) = g.1.finitePart (ofQuotient (Quotient.mk _ z)) at hz
  rw [finitePart_of_eq_coe ha.symm, finitePart_of_eq_coe hb.symm] at hz
  rw [← ha, ← hb, hz]

private def frickeZeroOneHolo (_hN : 4 ≤ N) :
    holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) :=
  ⟨frickeMeromorphicFunction ![0, 1], by
    rw [mem_holomorphicSubalgebra, Set.forall_mem_range]; intro p; induction p using Quotient.inductionOn with
    | h z => rw [frickeMeromorphicFunction_ofQuotient_mk]; exact OnePoint.coe_ne_infty _⟩

private def jHolo (N : ℕ) [NeZero N] :
    holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R))) :=
  ⟨Subgroup.compactifiedQuotientComap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    ModularGroup.jMeromorphicFunction, compactifiedQuotientComap_jMeromorphicFunction_mem_holomorphicSubalgebra⟩

/-- Exact polynomial identity in `𝒪(Y(N))` expressing `f_{![0, 1]}` in terms of `(a, b, Δ⁻¹)`. -/
theorem frickeMeromorphicFunction_zero_one_eq_poly (hN : 4 ≤ N) :
    frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N) =
      let a := tateAMero (N := N) hN; let b := tateBMero (N := N) hN; let dInv := tateΔInvMero (N := N) hN
      let W := WeierstrassCurve.tateNormalForm a b;
      algebraMap ℂ _ (-(12 * (N : ℂ) ^ 2)⁻¹) * W.b₂ * W.c₄ * W.c₆ * dInv := by
  let S := holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R)))
  let aH : S := ⟨tateAMero hN, tateAMero_mem_holo hN⟩
  let bH : S := ⟨tateBMero hN, tateBMero_mem_holo hN⟩
  let dH : S := ⟨tateΔInvMero hN, tateΔInvMero_mem_holo hN⟩
  let WH := WeierstrassCurve.tateNormalForm aH bH
  let rhsH : S := algebraMap ℂ _ (-(12 * (N : ℂ) ^ 2)⁻¹) * WH.b₂ * WH.c₄ * WH.c₆ * dH
  have hEq : frickeZeroOneHolo (N := N) hN = rhsH := eq_of_holoEval_eq fun z ↦ by
    have lhs_z : holoEval z (frickeZeroOneHolo hN) = frickeFunction ![0, 1] z :=
      finitePart_of_eq_coe (frickeMeromorphicFunction_ofQuotient_mk ![0, 1] z)
    have halg (c : ℂ) : holoEval z (algebraMap ℂ S c) = c := AlgHom.commutes (holoEval z) c
    rw [lhs_z, frickeFunction_zero_one_eq_tateNormalForm hN z]
    simp only [rhsH, WH, aH, bH, dH, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.tateNormalForm_a₁,
      WeierstrassCurve.tateNormalForm_a₂, WeierstrassCurve.tateNormalForm_a₃,
      WeierstrassCurve.tateNormalForm_a₄, WeierstrassCurve.tateNormalForm_a₆,
      map_mul, map_sub, map_add, map_pow, map_neg, map_zero, map_ofNat, halg,
      holoEval_tateA, holoEval_tateB, holoEval_tateΔInv]
    ring
  have hv := congrArg S.val hEq
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_zero, map_ofNat, AlgHom.commutes,
    rhsH, WH, aH, bH, dH, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.tateNormalForm_a₁,
    WeierstrassCurve.tateNormalForm_a₂, WeierstrassCurve.tateNormalForm_a₃,
    WeierstrassCurve.tateNormalForm_a₄, WeierstrassCurve.tateNormalForm_a₆,
    Subalgebra.coe_val, frickeZeroOneHolo] at hv
  simpa [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆] using hv

/-- Exact polynomial identity in `𝒪(Y(N))` expressing `j` in terms of `(a, b, Δ⁻¹)`. -/
theorem jMeromorphicFunction_eq_poly (hN : 4 ≤ N) :
    Subgroup.compactifiedQuotientComap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction =
      (WeierstrassCurve.tateNormalForm (tateAMero (N := N) hN) (tateBMero (N := N) hN)).c₄ ^ 3 *
        tateΔInvMero (N := N) hN := by
  let S := holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R)))
  let aH : S := ⟨tateAMero hN, tateAMero_mem_holo hN⟩
  let bH : S := ⟨tateBMero hN, tateBMero_mem_holo hN⟩
  let dH : S := ⟨tateΔInvMero hN, tateΔInvMero_mem_holo hN⟩
  let rhsH : S := (WeierstrassCurve.tateNormalForm aH bH).c₄ ^ 3 * dH
  have hEq : jHolo N = rhsH := eq_of_holoEval_eq fun z ↦ by
    have lhs_z : holoEval z (jHolo N) = TauCeti.ModularForm.j z := by
      change (Subgroup.compactifiedQuotientComap _ ModularGroup.jMeromorphicFunction).finitePart _ = _
      exact finitePart_of_eq_coe (by simp)
    rw [lhs_z, j_eq_tateNormalForm hN z]
    simp only [rhsH, aH, bH, dH, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
      WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
      map_mul, map_sub, map_add, map_pow, map_zero, map_ofNat,
      holoEval_tateA, holoEval_tateB, holoEval_tateΔInv]
    ring
  have hv := congrArg S.val hEq
  simp only [map_mul, map_sub, map_add, map_pow, map_zero, map_ofNat,
    rhsH, aH, bH, dH, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
    WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
    Subalgebra.coe_val, jHolo] at hv
  simpa [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] using hv

end FrickeIdentity

end Lib.HilbertModularForms.Geometry.Classical.X1
