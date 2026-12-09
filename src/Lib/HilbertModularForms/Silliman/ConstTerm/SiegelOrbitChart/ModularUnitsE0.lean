module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ClassicalModularQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ModularUnitsE0Aux
public import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounded
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareHolomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeriesHolomorphy
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Weight-6 Eisenstein Unit at Arbitrary `ExactCuspStabilizer` (`ModularUnitsE0`)

Proves `classicalModularForm_eisenstein6 : ClassicalModularForm Γ 6 (eisenstein6 E)` and
`isUnit_classicalModularFormQSeries_eisenstein6` via `fourierCoeff_eisRem6_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

open SiegelAlgebraicity

section ModularUnitsE0

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

theorem isHolomorphic_eisRem6_and_eisenstein6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    IsHolomorphic (eisRem6 E) ∧ IsHolomorphic (eisenstein6 E) := by
  have hrem_hol : IsHolomorphic (eisRem6 E) := by
    intro x₀ hx₀
    let z₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x₀ w)
    have hz₀_coe : (fun w ↦ (z₀ w : ℂ)) = x₀ := funext fun w ↦ by
      simp [z₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hx₀ w)]
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z₀ w).im_pos
    let r : ℝ := m₀ / 4
    obtain ⟨u, hu_sum, hu_bd⟩ := exists_eisRem6_ball_majorant E z₀
    have hball_sub : ball x₀ (2 * r) ⊆ halfSpaceSet F := fun x hx w ↦ by
      have hm (v : InfinitePlace F) : m₀ ≤ (x₀ v).im := by
        rw [show (x₀ v).im = (z₀ v).im from congrArg Complex.im (congrFun hz₀_coe v).symm]
        exact Finset.inf'_le (f := fun u ↦ (z₀ u).im) (Finset.mem_univ v)
      have h1 := ball_im_ge hm hx w
      dsimp only [r] at h1; linarith
    refine (differentiableAt_tsum_of_uniform_ball_bound (by positivity : 0 < r) hu_sum
      (g := fun (q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧})
          (x : InfinitePlace F → ℂ) ↦
        eisQuotTerm E 6 even_six q.1 (fun w ↦ UpperHalfPlane.ofComplex (x w)))
      (fun q ↦ (eisQuotTerm_as_slash E q.1 ▸ (isHolomorphic_const 1).slash 6 (E.hΓ_pos (fiberRep q.1).2)).mono
        hball_sub)
      (fun q x hx ↦ hu_bd q x (by rwa [hz₀_coe]))).differentiableWithinAt
  refine ⟨hrem_hol, ?_⟩
  rw [show eisenstein6 E = (fun _ ↦ 1) + eisRem6 E from funext (eisenstein6_eq_one_add_eisRem6 E)]
  exact (isHolomorphic_const 1).add hrem_hol

/-- Weight-`6` `Γ`-modularity of `eisenstein6 E`. -/
theorem slash_eisenstein6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) : slash 6 γ (eisenstein6 E) = eisenstein6 E := by
  ext z
  let γ' : Γ := ⟨γ, hγ⟩
  unfold slash eisenstein6; rw [← tsum_mul_left]
  let mulR : Quotient (rightCosetSetoid (cuspStab Γ)) ≃ Quotient (rightCosetSetoid (cuspStab Γ)) :=
    { toFun := Quotient.lift (fun α : Γ ↦ ⟦α * γ'⟧) fun α₁ α₂ hrel ↦ Quotient.sound <| by
        have hrel' : α₁ * α₂⁻¹ ∈ cuspStab Γ := hrel
        change (α₁ * γ') * (α₂ * γ')⁻¹ ∈ cuspStab Γ; simpa [mul_assoc] using hrel'
      invFun := Quotient.lift (fun α : Γ ↦ ⟦α * γ'⁻¹⟧) fun α₁ α₂ hrel ↦ Quotient.sound <| by
        have hrel' : α₁ * α₂⁻¹ ∈ cuspStab Γ := hrel
        change (α₁ * γ'⁻¹) * (α₂ * γ'⁻¹)⁻¹ ∈ cuspStab Γ; simpa [mul_assoc] using hrel'
      left_inv := fun x ↦ by obtain ⟨α, rfl⟩ := Quotient.exists_rep x; change ⟦α * γ' * γ'⁻¹⟧ = ⟦α⟧; simp
      right_inv := fun x ↦ by obtain ⟨α, rfl⟩ := Quotient.exists_rep x; change ⟦α * γ'⁻¹ * γ'⟧ = ⟦α⟧; simp }
  conv_rhs => rw [← Equiv.tsum_eq mulR]
  refine tsum_congr fun q ↦ ?_; obtain ⟨α, rfl⟩ := Quotient.exists_rep q
  change automorphyFactor 6 γ z * automorphyFactor 6 α.1 (γ • z) = automorphyFactor 6 (α * γ').1 z
  calc automorphyFactor 6 γ z * automorphyFactor 6 α.1 (γ • z)
      = slash 6 γ (slash 6 α.1 (fun _ ↦ 1)) z := by unfold slash; ring
    _ = slash 6 (α.1 * γ) (fun _ ↦ 1) z := (congrFun (slash_mul 6 (E.hΓ_pos α.2) (E.hΓ_pos hγ) _) z).symm
    _ = automorphyFactor 6 (α * γ').1 z := by unfold slash; simp [γ']

/-- `eisenstein6 E` is a classical weight-`6` modular form for `Γ` (bounded at all cusps). -/
theorem classicalModularForm_eisenstein6 (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    ClassicalModularForm Γ 6 (eisenstein6 E) := by
  refine ⟨(isHolomorphic_eisRem6_and_eisenstein6 E).2, fun γ hγ ↦ slash_eisenstein6 E hγ, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨I_per, hper⟩ := exists_isPeriodic_slash_of_cong E (fun γ hγ ↦ slash_eisenstein6 E hγ) hγ₀
  obtain ⟨B_re, hBre_nn, hshift⟩ := exists_addReal_re_le I_per
  obtain ⟨I₀, hI₀⟩ := exists_fracIdeal_entries_mem γ₀
  let g : ℕ := Fintype.card (InfinitePlace F)
  let I_prod : (FractionalIdeal (𝓞 F)⁰ F)ˣ := E.I_row * I₀
  let δ' : ℝ := (FractionalIdeal.absNorm (I_prod : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ'_pos : 0 < δ' := absNorm_ideal_pos I_prod
  let zI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  let D_γ₀ : ℝ := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ₀) (zI w)‖
  have hDγ₀_pos : 0 < D_γ₀ := Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  let D_norm : ℝ := |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ (3 : ℝ)
  let K_non : ℝ := D_norm * (δ' ^ (-2 : ℤ) * ((Real.sqrt (2 + 2 * B_re ^ 2)) ^ (4 * g) * D_γ₀ ^ (-4 : ℤ)))
  let maj : Quotient (rightCosetSetoid (cuspStab Γ)) → ℝ := fun q ↦
    if (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 then
      D_norm * (∏ w : InfinitePlace F,
        ‖(realEmb w (((((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) : F) : ℂ)‖) ^ (-6 : ℤ)
    else K_non * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ)
  have hmaj_sum : Summable maj := by
    have hbase : Summable fun q ↦
        K_non * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) :=
      ((summable_denom_inv_pow_four E (γ₀ • zI)).mul_left K_non).congr_cofinite <| by
        rw [Filter.EventuallyEq, Filter.eventually_cofinite]
        exact (Set.finite_singleton (⟦1⟧ : Quotient (rightCosetSetoid (cuspStab Γ)))).subset fun q hq ↦ by
          by_contra hne; exact hq (by rw [show fiberRep q = Quotient.out q from ite_eq_right hne])
    refine hbase.congr_cofinite ?_; rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    have hsub : Set.Subsingleton {q : Quotient (rightCosetSetoid (cuspStab Γ)) |
        (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0} := fun q₁ hq₁ q₂ hq₂ ↦ by
      rw [← fiberRep_mk q₁, ← fiberRep_mk q₂]; refine Quotient.sound ?_
      change (((fiberRep q₁ * (fiberRep q₂)⁻¹).1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      rw [show (fiberRep q₁ * (fiberRep q₂)⁻¹).1 = ((fiberRep q₁).1 * γ₀) * ((fiberRep q₂).1 * γ₀)⁻¹ by
            rw [Subgroup.coe_mul, Subgroup.coe_inv]; group,
        Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hq₁, (upperTri_inv_entries hq₂).1]; ring
    exact hsub.finite.subset fun q hq ↦ by
      by_contra hne; have hne' : (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := hne
      exact hq (by dsimp only [maj]; rw [ite_eq_right hne'])
  rw [Asymptotics.isBigO_iff]; refine ⟨∑' q, maj q, ?_⟩
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici (1 : ℝ),
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop 1, fun z hz ↦ ?_⟩
  obtain ⟨β, hβ, hre_bd⟩ := hshift z; let z' := addReal β z
  have hz'_im (w : InfinitePlace F) : 1 ≤ (z' w).im := by simpa [z', addReal] using hz w (Set.mem_univ w)
  have hterm_eq (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
      automorphyFactor 6 γ₀ z' * eisQuotTerm E 6 even_six q (γ₀ • z') = automorphyFactor 6 ((fiberRep q).1 * γ₀) z' := by
    rw [eisQuotTerm_as_slash E q]
    change slash 6 γ₀ (slash 6 (fiberRep q).1 (fun _ ↦ 1)) z' = _
    rw [← slash_mul 6 (E.hΓ_pos (fiberRep q).2) hγ₀]; unfold slash; ring
  have hsum_nz := summable_norm_eisQuotTerm E (γ₀ • z')
  have hle_sum : ‖slash 6 γ₀ (eisenstein6 E) z‖ ≤
      ∑' q : Quotient (rightCosetSetoid (cuspStab Γ)), ‖automorphyFactor 6 ((fiberRep q).1 * γ₀) z'‖ := by
    rw [show slash 6 γ₀ (eisenstein6 E) z = slash 6 γ₀ (eisenstein6 E) z' from (hper β hβ z).symm]
    unfold slash eisenstein6; rw [norm_mul]
    calc ‖automorphyFactor 6 γ₀ z'‖ * ‖∑' q, eisQuotTerm E 6 even_six q (γ₀ • z')‖
        ≤ ‖automorphyFactor 6 γ₀ z'‖ * ∑' q, ‖eisQuotTerm E 6 even_six q (γ₀ • z')‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_nz) (norm_nonneg _)
      _ = ∑' q, ‖automorphyFactor 6 ((fiberRep q).1 * γ₀) z'‖ := by
          rw [← tsum_mul_left]; refine tsum_congr fun q ↦ by rw [← norm_mul, hterm_eq q]
  change ‖slash 6 γ₀ (eisenstein6 E) z‖ ≤ (∑' q, maj q) * ‖(1 : ℂ)‖
  rw [norm_one, mul_one]
  refine hle_sum.trans (Summable.tsum_le_tsum (fun q ↦ ?_)
    (by
      rw [show (fun q ↦ ‖automorphyFactor 6 ((fiberRep q).1 * γ₀) z'‖) =
          fun q ↦ ‖automorphyFactor 6 γ₀ z'‖ * ‖eisQuotTerm E 6 even_six q (γ₀ • z')‖ from
          funext fun q ↦ by rw [← norm_mul, hterm_eq q]]
      exact hsum_nz.mul_left _) hmaj_sum)
  let α : GL (Fin 2) F := (fiberRep q).1 * γ₀
  have hdet_α : |(Algebra.norm ℚ (α.det : F) : ℝ)| = |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| := by
    dsimp only [α]; rw [map_mul, Units.val_mul, map_mul, Rat.cast_mul, abs_mul, E.hdet_norm _ (fiberRep q).2, one_mul]
  have haut_eq : ‖automorphyFactor 6 α z'‖ =
      D_norm * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^ (-6 : ℤ) := by
    unfold automorphyFactor detNormFactor
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      hdet_α, show ((6 : ℤ) : ℝ) / 2 = 3 by norm_num, norm_prod]
    simp_rw [norm_zpow, Finset.prod_zpow]; rfl
  rw [haut_eq]; dsimp only [maj]
  split_ifs with h10
  · refine le_of_eq ?_; congr 2; refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hden : UpperHalfPlane.denom (toGLReal w α) (z' w) =
        (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z' w : ℂ) +
        (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by simp [UpperHalfPlane.denom, toGLReal]
    rw [hden, show (α : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from h10]; simp [α]
  · have hα10_mem : (α : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I_prod : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (α : Matrix (Fin 2) (Fin 2) F) 1 0 =
          ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0 +
          ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 1 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 by
        simp [α, Matrix.mul_apply, Fin.sum_univ_two]]
      exact Submodule.add_mem _ (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 0) (hI₀ 0 0))
        (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 1) (hI₀ 1 0))
    have hshim : δ' ≤ ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖ := by
      have him_ge : 1 ≤ ∏ w : InfinitePlace F, (z' w).im := by
        calc (1 : ℝ) = ∏ _ : InfinitePlace F, (1 : ℝ) := by simp
          _ ≤ ∏ w, (z' w).im := by gcongr with w; exact hz'_im w
      exact (le_mul_of_one_le_right hδ'_pos.le him_ge).trans (denom_prod_ge_of_c_ne_zero hα10_mem h10 z')
    have hpw (w : InfinitePlace F) : ‖UpperHalfPlane.denom (toGLReal w α) (zI w)‖ ≤
        Real.sqrt (2 + 2 * B_re ^ 2) * ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖ := by
      have hden_eq (τ : HilbertHalfSpace F) : UpperHalfPlane.denom (toGLReal w α) (τ w) =
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by simp [UpperHalfPlane.denom, toGLReal]
      rw [hden_eq zI, hden_eq z']
      exact norm_denom_I_le_of_re_le_im_ge _ _ B_re hBre_nn (z' w) (hre_bd w) (hz'_im w)
    have h4 := denom_inv_four_le_of_pw α z' zI (Real.sqrt_nonneg _) hpw
    have hDI_eq : ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (zI w)‖ =
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) * D_γ₀ := by
      dsimp only [D_γ₀]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [show toGLReal w α = toGLReal w (fiberRep q).1 * toGLReal w γ₀ from map_mul _ _ _,
        upperHalfPlane_denom_mul _ _ (toGLReal_det_pos hγ₀ w), norm_mul]; rfl
    rw [hDI_eq, mul_zpow] at h4
    let D' : ℝ := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖
    have h4' : (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^ (-4 : ℤ) ≤
        (Real.sqrt (2 + 2 * B_re ^ 2) ^ (4 * g) * D_γ₀ ^ (-4 : ℤ)) * D' ^ (-4 : ℤ) := by
      refine h4.trans_eq ?_; dsimp only [D']; ring
    have h6 := denom_six_split_le (Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _))
      hδ'_pos hshim h4'
    exact (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by dsimp only [K_non, D']; ring)

/-- The `0`-th Fourier coefficient of `eisRem6 E` vanishes (`eisRem6` decays as `Y → ∞`). -/
theorem fourierCoeff_eisRem6_zero (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    fourierCoeff (dualFracUnitM M_hi) (eisRem6 E) 0 = 0 := by
  let I := dualFracUnitM M_hi; let g : ℕ := Fintype.card (InfinitePlace F)
  let δ : ℝ := (FractionalIdeal.absNorm (E.I_row : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ_pos : 0 < δ := absNorm_ideal_pos E.I_row
  let e := basisOfFractionalIdeal F I
  let B_cube : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|
  have hB_nn : 0 ≤ B_cube := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ (Classical.arbitrary _)))
  let zI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  let S₄ : ℝ := ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧},
    (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ)
  have hS₄_sum : Summable fun q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} ↦
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) :=
    (summable_denom_inv_pow_four E zI).subtype _
  let C_rem : ℝ := (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * S₄
  have hhol := isHolomorphic_eisRem6_and_eisenstein6 E
  have hper_E := isPeriodic_dualFracUnitM_of_mod E fun γ hγ ↦ slash_eisenstein6 E hγ
  have hper_rem : IsPeriodic I (eisRem6 E) := fun β hβ z ↦ by
    have h1 := eisenstein6_eq_one_add_eisRem6 E (addReal β z)
    rw [hper_E β hβ z, eisenstein6_eq_one_add_eisRem6 E z] at h1; exact add_left_cancel h1.symm
  have hbd (Y : ℝ) (hY1 : 1 ≤ Y) (t : _) (ht : t ∈ unitCube I) :
      ‖eisRem6 E (realLinCombAt I (fun _ ↦ Y) (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t)‖ ≤
        C_rem * (δ * Y ^ g) ^ (-2 : ℤ) := by
    let z := realLinCombAt I (fun _ ↦ Y) (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t
    have hz_im (w : InfinitePlace F) : (z w).im = Y := realLinCombAt_im I _ _ t w
    have hz_re (w : InfinitePlace F) : |(z w).re| ≤ B_cube := by
      have hre : (z w).re = ∑ j, t j * realEmb w (e j) := by simp [z, realLinCombAt, e]
      rw [hre]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (ht j (Set.mem_univ j)).1]
        exact (mul_le_mul_of_nonneg_right (ht j (Set.mem_univ j)).2 (abs_nonneg _)).trans_eq (one_mul _)).trans
        (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w))
    have hprod_im : ∏ w : InfinitePlace F, (z w).im = Y ^ g := by
      simp_rw [hz_im, Finset.prod_const, Finset.card_univ]; rfl
    have hterm_le (q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧}) :
        ‖eisQuotTerm E 6 even_six q.1 z‖ ≤ (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-2 : ℤ) *
          (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) := by
      have hshim : δ * Y ^ g ≤ ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ := by
        simpa [hprod_im] using denom_prod_ge_of_c_ne_zero (E.hrow_mem _ (fiberRep q.1).2 1 0) (fiberRep_10_ne_zero q.2) z
      have hpw (w : InfinitePlace F) : ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (zI w)‖ ≤
          Real.sqrt (2 + 2 * B_cube ^ 2) * ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ := by
        have hden_eq (τ : HilbertHalfSpace F) : UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (τ w) =
            (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
            (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
          simp [UpperHalfPlane.denom, toGLReal]
        rw [hden_eq zI, hden_eq z]
        exact norm_denom_I_le_of_re_le_im_ge _ _ B_cube hB_nn (z w) (hz_re w) (by rw [hz_im w]; exact hY1)
      rw [norm_eisQuotTerm_eq]
      refine (denom_six_split_le (Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _))
        (by positivity) hshim (denom_inv_four_le_of_pw (fiberRep q.1).1 z zI (Real.sqrt_nonneg _) hpw)).trans_eq ?_
      dsimp only [g]; rw [show fiberRep q.1 = Quotient.out q.1 from ite_eq_right q.2]; ring
    have hsum_rem := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hS₄_sum.mul_left _)
    exact (norm_tsum_le_tsum_norm hsum_rem).trans ((Summable.tsum_le_tsum hterm_le hsum_rem
      (hS₄_sum.mul_left _)).trans_eq (by rw [tsum_mul_left]; dsimp only [C_rem, S₄]; ring))
  have ht : Tendsto (fun Y : ℝ ↦ C_rem * (δ * Y ^ g) ^ (-2 : ℤ)) atTop (𝓝 0) := by
    have hY := Filter.Tendsto.const_mul_atTop hδ_pos
      (tendsto_pow_atTop (Fintype.card_pos (α := InfinitePlace F)).ne')
    have hzp : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℤ)) atTop (𝓝 0) := by
      simpa only [← Real.rpow_intCast, show ((-2 : ℤ) : ℝ) = -(2 : ℝ) by norm_num] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using (hzp.comp hY).const_mul C_rem
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖fourierCoeff I (eisRem6 E) 0‖) atTop (𝓝 _)) ht
    (Filter.eventually_atTop.mpr ⟨1, fun Y hY1 ↦ by
      simpa using norm_fourierCoeff_le_exp hhol.1 hper_rem (fun _ ↦ Y)
        (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) (hbd Y hY1) 0⟩))

/-- The weight-`6` Eisenstein `q`-series has constant term `1`, hence is a unit in `FormalRingQ0Lat`. -/
theorem isUnit_classicalModularFormQSeries_eisenstein6
    (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    IsUnit (classicalModularFormQSeries E even_six (classicalModularForm_eisenstein6 E)) := by
  let I := dualFracUnitM M_hi
  have h1 : fourierCoeff I (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) 0 = 1 := by
    rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
    have he0 : ∀ z : HilbertHalfSpace F, (1 : ℂ) * (eF (0 : F) z)⁻¹ = eF (0 : F) z := fun z ↦ by simp [eF]
    simp_rw [he0, Lib.HilbertModularForms.Silliman.Theta.integral_unitCube_eF_eq I
      (Submodule.zero_mem _)]; simp
  have hconst : FormalRingQ0Lat.constCoeffHom ℂ
      (classicalModularFormQSeries E even_six (classicalModularForm_eisenstein6 E)) = 1 := by
    change fourierCoeff I (eisenstein6 E) (PosSupport.zero M_hi).1 = 1
    rw [show (PosSupport.zero M_hi).1 = 0 from rfl,
      show eisenstein6 E = (fun _ ↦ (1 : ℂ)) + eisRem6 E from funext (eisenstein6_eq_one_add_eisRem6 E),
      fourierCoeff_add I (isHolomorphic_const 1) (isHolomorphic_eisRem6_and_eisenstein6 E).1 0,
      h1, fourierCoeff_eisRem6_zero E, add_zero]
  rw [isUnit_iff_constCoeff_formalRingQ0Lat]
  change IsUnit (FormalRingQ0Lat.constCoeffHom ℂ
    (classicalModularFormQSeries E even_six (classicalModularForm_eisenstein6 E)))
  rw [hconst]
  exact isUnit_one

end ModularUnitsE0

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
