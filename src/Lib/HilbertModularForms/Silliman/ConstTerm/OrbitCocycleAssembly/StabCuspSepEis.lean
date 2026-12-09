module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ModularUnitsE0
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeriesHolomorphy
import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of Slashed Weight-6 Eisenstein Series at Other Cusps

For `E : ExactCuspStabilizer Γ L M_hi hL U hU hUL` and `δ ∈ GL2Plus F` normalizing `Γ`:
1. `classicalModularForm_slash_of_norm`: `slash k δ f` is again a `ClassicalModularForm Γ k`.
2. `fourierCoeff_slash_eisenstein6_zero`: if `∀ α ∈ Γ, (α * δ) 1 0 ≠ 0`, then
   `fourierCoeff (dualFracUnitM M_hi) (slash 6 δ (eisenstein6 E)) 0 = 0`.
3. `constCoeff_eisenstein6_eq_one`: `constCoeffHom (classicalModularFormQSeries E ...).1.1 = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section StabCuspSepEis

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Slashing a `ClassicalModularForm Γ k` by any `δ ∈ GL2Plus F` normalizing `Γ` yields a
`ClassicalModularForm Γ k`. -/
theorem classicalModularForm_slash_of_norm
    (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) {k : ℤ}
    {f : HilbertHalfSpace F → ℂ} (hf : ClassicalModularForm Γ k f)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F)
    (hnorm : ∀ α ∈ Γ, δ * α * δ⁻¹ ∈ Γ) :
    ClassicalModularForm Γ k (slash k δ f) := by
  refine ⟨hf.1.slash k hδ, fun α hα ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
  · have hα' : δ * α * δ⁻¹ ∈ Γ := hnorm α hα
    rw [← slash_mul k hδ (E.hΓ_pos hα), show δ * α = (δ * α * δ⁻¹) * δ by group,
      slash_mul k (E.hΓ_pos hα') hδ, hf.2.1 _ hα']
  · rw [← slash_mul k hδ hγ₀]
    exact hf.2.2 (δ * γ₀) (mul_mem hδ hγ₀)

/-- If `δ ∈ GL2Plus F` normalizes `Γ` and does not send the cusp `∞` to the `Γ`-orbit of `∞`
(`∀ α ∈ Γ, (α * δ) 1 0 ≠ 0`), then the constant Fourier coefficient of `slash 6 δ (eisenstein6 E)`
on `dualFracUnitM M_hi` vanishes. -/
theorem fourierCoeff_slash_eisenstein6_zero
    (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F)
    (hnorm : ∀ α ∈ Γ, δ * α * δ⁻¹ ∈ Γ)
    (h10 : ∀ α ∈ Γ, ((α * δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    fourierCoeff (dualFracUnitM M_hi) (slash 6 δ (eisenstein6 E)) 0 = 0 := by
  classical
  let I := dualFracUnitM M_hi
  let g : ℕ := Fintype.card (InfinitePlace F)
  obtain ⟨I₀, hI₀⟩ := exists_fracIdeal_entries_mem δ
  let I_prod : (FractionalIdeal (𝓞 F)⁰ F)ˣ := E.I_row * I₀
  let δ' : ℝ := (FractionalIdeal.absNorm (I_prod : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ'_pos : 0 < δ' := absNorm_ideal_pos I_prod
  let e := basisOfFractionalIdeal F I
  let B_cube : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|
  have hB_nn : 0 ≤ B_cube :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
        (Finset.mem_univ (Classical.arbitrary _)))
  let zI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  let D_δ : ℝ := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w δ) (zI w)‖
  let D_norm : ℝ := |(Algebra.norm ℚ (δ.det : F) : ℝ)| ^ (3 : ℝ)
  let term₄ : Quotient (rightCosetSetoid (cuspStab Γ)) → ℝ := fun q ↦
    (∏ w : InfinitePlace F,
      ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((δ • zI) w)‖) ^ (-4 : ℤ)
  have hS₄_sum : Summable term₄ :=
    (summable_denom_inv_pow_four E (δ • zI)).congr_cofinite <| by
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      exact (Set.finite_singleton (⟦1⟧ : Quotient (rightCosetSetoid (cuspStab Γ)))).subset
        fun q hq ↦ by
          by_contra hne
          exact hq (by dsimp only [term₄]; rw [show fiberRep q = Quotient.out q from ite_eq_right hne])
  let K_c : ℝ := D_norm * ((Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * D_δ ^ (-4 : ℤ))
  let C_rem : ℝ := K_c * ∑' q, term₄ q
  have hmod := classicalModularForm_slash_of_norm E (classicalModularForm_eisenstein6 E) hδ hnorm
  have hper : IsPeriodic I (slash 6 δ (eisenstein6 E)) := isPeriodic_dualFracUnitM_of_mod E hmod.2.1
  have hbd (Y : ℝ) (hY1 : 1 ≤ Y) (t : _) (ht : t ∈ unitCube I) :
      ‖slash 6 δ (eisenstein6 E)
          (realLinCombAt I (fun _ ↦ Y) (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t)‖ ≤
        C_rem * (δ' * Y ^ g) ^ (-2 : ℤ) := by
    let z := realLinCombAt I (fun _ ↦ Y) (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t
    have hz_im (w : InfinitePlace F) : (z w).im = Y := realLinCombAt_im I _ _ t w
    have hz_re (w : InfinitePlace F) : |(z w).re| ≤ B_cube := by
      have hre : (z w).re = ∑ j, t j * realEmb w (e j) := by simp [z, realLinCombAt, e]
      rw [hre]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (ht j (Set.mem_univ j)).1]
        exact (mul_le_mul_of_nonneg_right (ht j (Set.mem_univ j)).2 (abs_nonneg _)).trans_eq
          (one_mul _)).trans
        (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w))
    have hprod_im : ∏ w : InfinitePlace F, (z w).im = Y ^ g := by
      simp_rw [hz_im, Finset.prod_const, Finset.card_univ]; rfl
    have hterm_eq (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
        automorphyFactor 6 δ z * eisQuotTerm E 6 even_six q (δ • z) =
          automorphyFactor 6 ((fiberRep q).1 * δ) z := by
      rw [eisQuotTerm_as_slash E q]
      change slash 6 δ (slash 6 (fiberRep q).1 (fun _ ↦ 1)) z = _
      rw [← slash_mul 6 (E.hΓ_pos (fiberRep q).2) hδ]; unfold slash; ring
    have hsum_nz := summable_norm_eisQuotTerm E (δ • z)
    have hle_sum : ‖slash 6 δ (eisenstein6 E) z‖ ≤
        ∑' q : Quotient (rightCosetSetoid (cuspStab Γ)),
          ‖automorphyFactor 6 ((fiberRep q).1 * δ) z‖ := by
      unfold slash eisenstein6; rw [norm_mul]
      calc ‖automorphyFactor 6 δ z‖ * ‖∑' q, eisQuotTerm E 6 even_six q (δ • z)‖
          ≤ ‖automorphyFactor 6 δ z‖ * ∑' q, ‖eisQuotTerm E 6 even_six q (δ • z)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_nz) (norm_nonneg _)
        _ = ∑' q, ‖automorphyFactor 6 ((fiberRep q).1 * δ) z‖ := by
            rw [← tsum_mul_left]; refine tsum_congr fun q ↦ by rw [← norm_mul, hterm_eq q]
    have hterm_le (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
        ‖automorphyFactor 6 ((fiberRep q).1 * δ) z‖ ≤
          (K_c * (δ' * Y ^ g) ^ (-2 : ℤ)) * term₄ q := by
      let α : GL (Fin 2) F := (fiberRep q).1 * δ
      have hdet_α : |(Algebra.norm ℚ (α.det : F) : ℝ)| = |(Algebra.norm ℚ (δ.det : F) : ℝ)| := by
        dsimp only [α]
        rw [map_mul, Units.val_mul, map_mul, Rat.cast_mul, abs_mul,
          E.hdet_norm _ (fiberRep q).2, one_mul]
      have haut_eq : ‖automorphyFactor 6 α z‖ =
          D_norm * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ (-6 : ℤ) := by
        unfold automorphyFactor detNormFactor
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          hdet_α, show ((6 : ℤ) : ℝ) / 2 = 3 by norm_num, norm_prod]
        simp_rw [norm_zpow, Finset.prod_zpow]; rfl
      have hα10_mem : (α : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I_prod : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (α : Matrix (Fin 2) (Fin 2) F) 1 0 =
            ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 0 * (δ : Matrix (Fin 2) (Fin 2) F) 0 0 +
            ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 1 * (δ : Matrix (Fin 2) (Fin 2) F) 1 0 by
          simp [α, Matrix.mul_apply, Fin.sum_univ_two]]
        exact Submodule.add_mem _
          (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 0) (hI₀ 0 0))
          (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 1) (hI₀ 1 0))
      have hshim : δ' * Y ^ g ≤
          ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖ := by
        simpa [hprod_im] using denom_prod_ge_of_c_ne_zero hα10_mem (h10 _ (fiberRep q).2) z
      have hpw (w : InfinitePlace F) : ‖UpperHalfPlane.denom (toGLReal w α) (zI w)‖ ≤
          Real.sqrt (2 + 2 * B_cube ^ 2) * ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖ := by
        have hden_eq (τ : HilbertHalfSpace F) : UpperHalfPlane.denom (toGLReal w α) (τ w) =
            (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
            (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
          simp [UpperHalfPlane.denom, toGLReal]
        rw [hden_eq zI, hden_eq z]
        exact norm_denom_I_le_of_re_le_im_ge _ _ B_cube hB_nn (z w) (hz_re w) (by rw [hz_im w]; exact hY1)
      have h4 := denom_inv_four_le_of_pw α z zI (Real.sqrt_nonneg _) hpw
      have hDI_eq : ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (zI w)‖ =
          (∏ w : InfinitePlace F,
            ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((δ • zI) w)‖) * D_δ := by
        dsimp only [D_δ]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [show toGLReal w α = toGLReal w (fiberRep q).1 * toGLReal w δ from map_mul _ _ _,
          upperHalfPlane_denom_mul _ _ (toGLReal_det_pos hδ w), norm_mul]; rfl
      rw [hDI_eq, mul_zpow] at h4
      have h4' : (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ (-4 : ℤ) ≤
          (Real.sqrt (2 + 2 * B_cube ^ 2) ^ (4 * g) * D_δ ^ (-4 : ℤ)) * term₄ q := by
        refine h4.trans_eq ?_; dsimp only [term₄, g]; ring
      have h6 := denom_six_split_le
        (Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _))
        (by positivity : 0 < δ' * Y ^ g) hshim h4'
      rw [haut_eq]
      exact (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq
        (by dsimp only [K_c]; ring)
    have hsum_aut : Summable fun q ↦ ‖automorphyFactor 6 ((fiberRep q).1 * δ) z‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hS₄_sum.mul_left _)
    exact hle_sum.trans ((Summable.tsum_le_tsum hterm_le hsum_aut (hS₄_sum.mul_left _)).trans_eq
      (by rw [tsum_mul_left]; dsimp only [C_rem]; ring))
  have ht : Tendsto (fun Y : ℝ ↦ C_rem * (δ' * Y ^ g) ^ (-2 : ℤ)) atTop (𝓝 0) := by
    have hY := Filter.Tendsto.const_mul_atTop hδ'_pos
      (tendsto_pow_atTop (Fintype.card_pos (α := InfinitePlace F)).ne')
    have hzp : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℤ)) atTop (𝓝 0) := by
      simpa only [← Real.rpow_intCast, show ((-2 : ℤ) : ℝ) = -(2 : ℝ) by norm_num] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using (hzp.comp hY).const_mul C_rem
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖fourierCoeff I (slash 6 δ (eisenstein6 E)) 0‖) atTop (𝓝 _))
    ht (Filter.eventually_atTop.mpr ⟨1, fun Y hY1 ↦ by
      simpa using norm_fourierCoeff_le_exp hmod.1 hper (fun _ ↦ Y)
        (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) (hbd Y hY1) 0⟩))

/-- The constant coefficient of the `q`-series of `eisenstein6 E` equals `1`. -/
theorem constCoeff_eisenstein6_eq_one (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL) :
    FormalQSeries.constCoeffHom
      (classicalModularFormQSeries E even_six (classicalModularForm_eisenstein6 E)).1.1 = 1 := by
  let I := dualFracUnitM M_hi
  have h1 : fourierCoeff I (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) 0 = 1 := by
    rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
    have he0 : ∀ z : HilbertHalfSpace F, (1 : ℂ) * (eF (0 : F) z)⁻¹ = eF (0 : F) z := fun z ↦ by simp [eF]
    simp_rw [he0, Lib.HilbertModularForms.Silliman.Theta.integral_unitCube_eF_eq I
      (Submodule.zero_mem _)]; simp
  change fourierCoeff I (eisenstein6 E) (PosSupport.zero M_hi).1 = 1
  rw [show (PosSupport.zero M_hi).1 = 0 from rfl,
    show eisenstein6 E = (fun _ ↦ (1 : ℂ)) + eisRem6 E from funext (eisenstein6_eq_one_add_eisRem6 E),
    fourierCoeff_add I (isHolomorphic_const 1) (isHolomorphic_eisRem6_and_eisenstein6 E).1 0,
    h1, fourierCoeff_eisRem6_zero E, add_zero]

end StabCuspSepEis

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
