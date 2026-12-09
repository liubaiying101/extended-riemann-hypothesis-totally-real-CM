module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeries
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounds
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Convergence and Modularity of Hilbert Poincaré Series (`PoincareConvergence`)

For `E : ExactCuspStabilizer Γ L M_hi hL U hU hUL`, `2 ≤ [F : ℚ]`, even `k ≥ 6`, `ν ∈ L` totally
positive:
1. `tsum_norm_poincareFiber_le`: fiberwise bound over `U`.
2. `exists_poincareRem_ball_majorant`: uniform summable majorant for the `c ≠ 0` fibers on a polydisc.
3. `summable_norm_poincareTermQuot_prod` & `poincareSeries_eq_tsum_unip_and_split`: absolute
   convergence, identification with the `cuspStabUnip Γ \ Γ` sum, and `c = 0` + `c ≠ 0` splitting.
4. `slash_poincareSeries`: weight-`k` `Γ`-modularity.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareConvergence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Norm of `automorphyFactor k γ z` for `γ ∈ Γ` (where `|N(det γ)| = 1`). -/
lemma norm_automorphyFactor_of_det_norm_one {k : ℤ} {γ : GL (Fin 2) F}
    (hdet : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1) (z : HilbertHalfSpace F) :
    ‖automorphyFactor k γ z‖ =
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ (-(k : ℝ)) := by
  unfold automorphyFactor detNormFactor
  rw [hdet, Real.one_rpow, Complex.ofReal_one, one_mul, norm_prod]
  simp_rw [norm_zpow, Finset.prod_zpow, ← Real.rpow_intCast, Int.cast_neg]

/-- Product of imaginary parts under `γ ∈ Γ` (where `|N(det γ)| = 1`). -/
lemma prod_im_smul_of_det_norm_one {γ : GL (Fin 2) F}
    (hdet : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1) (z : HilbertHalfSpace F) :
    ∏ w : InfinitePlace F, ((γ • z) w).im =
      (∏ w : InfinitePlace F, (z w).im) /
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ 2 := by
  have hw (w : InfinitePlace F) : ((γ • z) w).im =
      |realEmb w (γ.det : F)| * (z w).im /
        ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ ^ 2 := by
    rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    congr 2
    have hd : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    rw [hd]
  simp_rw [hw, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, ← Finset.abs_prod]
  rw [prod_realEmb_eq_norm, hdet, one_mul]

section WithStabilizer

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Fiberwise absolute bound for `poincareTermQuot` over `u : U` at any right coset `q`. -/
theorem tsum_norm_poincareFiber_le (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν) :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (k : ℤ) (hk : Even k) (q : Quotient (rightCosetSetoid (cuspStab Γ)))
        (z : HilbertHalfSpace F),
        Summable (fun u : U ↦ ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z‖) ∧
        (∑' u : U, ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z‖) ≤
          C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / Fintype.card (InfinitePlace F)) *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) (z w)‖) ^
              ((2 : ℝ) / Fintype.card (InfinitePlace F) - (k : ℝ)) := by
  obtain ⟨C_U, hCU_pos, hCU⟩ := tsum_norm_eF_orbit_le hν_pos
  refine ⟨C_U, hCU_pos, fun k hk q z ↦ ?_⟩
  let γ := (fiberRep q).1
  have hdet : |(Algebra.norm ℚ (γ.det : F) : ℝ)| = 1 := E.hdet_norm γ (fiberRep q).2
  have hnorm_eq (u : U) :
      ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z‖ =
        ‖automorphyFactor k γ z‖ * ‖eF (((u.1 : 𝓞 F) : F) * ν) (γ • z)‖ := by
    rw [poincareTermQuot_cosetFiberEquiv, norm_mul]
  obtain ⟨hsum_eF, hle_eF⟩ := hCU U hU (γ • z)
  have hsum : Summable (fun u : U ↦ ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) z‖) := by
    simp_rw [hnorm_eq]; exact hsum_eF.mul_left _
  refine ⟨hsum, ?_⟩
  simp_rw [hnorm_eq, tsum_mul_left]
  let g : ℕ := Fintype.card (InfinitePlace F)
  have him_pos : 0 < ∏ w : InfinitePlace F, (z w).im := Finset.prod_pos fun w _ ↦ (z w).im_pos
  have hden_pos : 0 < ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ :=
    Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hfactor : ‖automorphyFactor k γ z‖ *
      (∏ w : InfinitePlace F, ((γ • z) w).im) ^ (-(1 : ℝ) / (g : ℝ)) =
      (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) *
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^
          ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := by
    rw [norm_automorphyFactor_of_det_norm_one hdet z, prod_im_smul_of_det_norm_one hdet z,
      Real.div_rpow him_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hden_pos.le, div_eq_mul_inv, ← Real.rpow_neg hden_pos.le,
      show -((2 : ℕ) * (-(1 : ℝ) / (g : ℝ))) = (2 : ℝ) / (g : ℝ) by push_cast; ring,
      mul_left_comm, ← Real.rpow_add hden_pos, add_comm (-(k : ℝ)), ← sub_eq_add_neg]
  calc ‖automorphyFactor k γ z‖ * ∑' u : U, ‖eF (((u.1 : 𝓞 F) : F) * ν) (γ • z)‖
      ≤ ‖automorphyFactor k γ z‖ *
          (C_U * (∏ w : InfinitePlace F, ((γ • z) w).im) ^ (-(1 : ℝ) / (g : ℝ))) :=
        mul_le_mul_of_nonneg_left hle_eF (norm_nonneg _)
    _ = C_U * (‖automorphyFactor k γ z‖ *
          (∏ w : InfinitePlace F, ((γ • z) w).im) ^ (-(1 : ℝ) / (g : ℝ))) := by ring
    _ = C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) *
          (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^
            ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := by rw [hfactor]; ring

/-- Uniform summable majorant for the `c ≠ 0` fibers on a polydisc `ball z₀ (2 * r)` inside `ℍ^F`. -/
lemma exists_poincareRem_ball_majorant (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν)
    (z₀ : HilbertHalfSpace F) :
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im
    let r : ℝ := m₀ / 4
    ∃ (u : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} → ℝ),
      Summable u ∧
      ∀ q (x : InfinitePlace F → ℂ), x ∈ ball (fun w ↦ (z₀ w : ℂ)) (2 * r) →
        (∑' v : U, ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (v, q.1))
          (fun w ↦ UpperHalfPlane.ofComplex (x w))‖) ≤ u q := by
  intro m₀ r
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z₀ w).im_pos
  have hr_pos : 0 < r := by positivity
  obtain ⟨C_U, hCU_pos, hCU⟩ := tsum_norm_poincareFiber_le E hνL hν_pos
  let g : ℕ := Fintype.card (InfinitePlace F)
  let δ : ℝ := (FractionalIdeal.absNorm (E.I_row : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ_pos : 0 < δ := Rat.cast_pos.mpr <| lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero E.I_row)))
  let exp_rem : ℝ := (2 : ℝ) / (g : ℝ) - (k : ℝ) + 4
  have hexp_neg : exp_rem ≤ 0 := by
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have h2g : (2 : ℝ) / (g : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hg2
    have hk6' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    dsimp only [exp_rem]; linarith
  let K_bd : ℝ := C_U * ((m₀ / 2) ^ g) ^ (-(1 : ℝ) / (g : ℝ)) *
    (δ * (m₀ / 2) ^ g) ^ exp_rem * (2 : ℝ) ^ (4 * g)
  let u : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} → ℝ := fun q ↦
    K_bd * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (z₀ w)‖) ^ (-4 : ℤ)
  have hu_sum : Summable u :=
    ((summable_denom_inv_pow_four E z₀).subtype _).mul_left K_bd
  refine ⟨u, hu_sum, fun q x hx ↦ ?_⟩
  have hxim (w : InfinitePlace F) : m₀ / 2 ≤ (x w).im := by
    have hdist : ‖x w - (z₀ w : ℂ)‖ < 2 * r := by
      simpa [dist_eq_norm] using (dist_le_pi_dist x (fun v ↦ (z₀ v : ℂ)) w).trans_lt (mem_ball.mp hx)
    have him_diff : |(x w).im - (z₀ w).im| ≤ ‖x w - (z₀ w : ℂ)‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (x w - (z₀ w : ℂ))
    have hge : m₀ ≤ (z₀ w).im := Finset.inf'_le (fun v ↦ (z₀ v).im) (Finset.mem_univ w)
    have h1 := (abs_le.mp (him_diff.trans hdist.le)).1
    dsimp only [r] at h1; linarith
  let z : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x w)
  have hz_coe (w : InfinitePlace F) : (z w : ℂ) = x w := by
    have hpos : 0 < (x w).im := lt_of_lt_of_le (by positivity) (hxim w)
    simp [z, UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  have hz_im (w : InfinitePlace F) : m₀ / 2 ≤ (z w).im := by
    have := hz_coe w; rw [show (z w).im = (x w).im from congrArg Complex.im this]; exact hxim w
  have hprod_im_ge : (m₀ / 2) ^ g ≤ ∏ w : InfinitePlace F, (z w).im := by
    dsimp only [g]; rw [← Finset.card_univ, ← Finset.prod_const (b := m₀ / 2)]
    gcongr with w
    · exact hz_im w
  have hfib_eq : fiberRep q.1 = Quotient.out q.1 := ite_eq_right q.2
  have hden_shim : δ * (m₀ / 2) ^ g ≤
      ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ := by
    have h1 := denom_prod_ge_of_c_ne_zero (E.hrow_mem _ (fiberRep q.1).2 1 0)
      (fiberRep_10_ne_zero q.2) z
    exact (mul_le_mul_of_nonneg_left hprod_im_ge hδ_pos.le).trans h1
  have hden_cmp : ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z₀ w)‖ ≤
      (2 : ℝ) ^ g * ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖ := by
    dsimp only [g]; rw [← Finset.card_univ, ← Finset.prod_const (b := (2 : ℝ)), ← Finset.prod_mul_distrib]
    gcongr with w
    have hdist : ‖(z w : ℂ) - (z₀ w : ℂ)‖ ≤ (z w).im := by
      rw [hz_coe w]
      have h1 : ‖x w - (z₀ w : ℂ)‖ < 2 * r := by
        simpa [dist_eq_norm] using (dist_le_pi_dist x (fun v ↦ (z₀ v : ℂ)) w).trans_lt (mem_ball.mp hx)
      have h2 := hz_im w
      dsimp only [r] at h1; linarith
    have hdiv : ‖(z w : ℂ) - (z₀ w : ℂ)‖ / (z w).im ≤ 1 := (div_le_one (z w).im_pos).mpr hdist
    have hle := denom_compare_le
      (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0))
      (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1)) (z w) (z₀ w)
    have h1 : UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z₀ w) =
        (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z₀ w : ℂ) +
        (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal]
    have h2 : UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w) =
        (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z w : ℂ) +
        (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal]
    rw [h1, h2]
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set D_z := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖
  set D_0 := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z₀ w)‖
  have hDz_pos : 0 < D_z := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hD0_pos : 0 < D_0 := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hpow_im : (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) ≤
      ((m₀ / 2) ^ g) ^ (-(1 : ℝ) / (g : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprod_im_ge (by
      have : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le)
  have hpow_rem : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) ≤
      (δ * (m₀ / 2) ^ g) ^ exp_rem * ((2 : ℝ) ^ (4 * g) * D_0 ^ (-4 : ℤ)) := by
    have hsplit : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) = D_z ^ exp_rem * D_z ^ (-4 : ℤ) := by
      rw [← Real.rpow_intCast D_z (-4 : ℤ), ← Real.rpow_add hDz_pos]
      congr 1; dsimp only [exp_rem]; push_cast; ring
    have h1 : D_z ^ exp_rem ≤ (δ * (m₀ / 2) ^ g) ^ exp_rem :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hden_shim hexp_neg
    have h2 : D_z ^ (-4 : ℤ) ≤ (2 : ℝ) ^ (4 * g) * D_0 ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, zpow_natCast]
      have hp4 : D_0 ^ 4 ≤ ((2 : ℝ) ^ g * D_z) ^ 4 := pow_le_pow_left₀ hD0_pos.le hden_cmp 4
      rw [mul_pow, ← pow_mul, mul_comm g 4] at hp4
      rw [le_mul_inv_iff₀ (pow_pos hD0_pos 4), inv_mul_eq_div, div_le_iff₀ (pow_pos hDz_pos 4)]
      linarith
    rw [hsplit]; gcongr
  have hstep1 : C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) *
        D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) ≤
      C_U * ((m₀ / 2) ^ g) ^ (-(1 : ℝ) / (g : ℝ)) *
        ((δ * (m₀ / 2) ^ g) ^ exp_rem * ((2 : ℝ) ^ (4 * g) * D_0 ^ (-4 : ℤ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow_im hCU_pos.le) hpow_rem
      (Real.rpow_nonneg hDz_pos.le _) (mul_nonneg hCU_pos.le (Real.rpow_nonneg (by positivity) _))
  refine (hCU k hk q.1 z).2.trans (hstep1.trans_eq ?_)
  dsimp only [u, K_bd, D_0]
  rw [hfib_eq]; simp only [mul_assoc]

/-- Absolute convergence of `poincareTermQuot` over `U × (cuspStab Γ \ Γ)`. -/
theorem summable_norm_poincareTermQuot_prod (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν)
    (z : HilbertHalfSpace F) :
    Summable fun p : U × Quotient (rightCosetSetoid (cuspStab Γ)) ↦
      ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E p) z‖ := by
  obtain ⟨C_U, _, hCU⟩ := tsum_norm_poincareFiber_le E hνL hν_pos
  obtain ⟨u, hu_sum, hu_bd⟩ := exists_poincareRem_ball_majorant E hg hk hk6 hνL hν_pos z
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  have hmem : (fun w ↦ (z w : ℂ)) ∈ ball (fun w ↦ (z w : ℂ)) (2 * (m₀ / 4)) :=
    mem_ball_self (by positivity)
  have hofC : (fun w ↦ UpperHalfPlane.ofComplex (z w : ℂ)) = z := funext fun w ↦ by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z w).im_pos]
  let f : Quotient (rightCosetSetoid (cuspStab Γ)) × U → ℝ :=
    fun p ↦ ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (p.2, p.1)) z‖
  have hf_fib (q : Quotient (rightCosetSetoid (cuspStab Γ))) : Summable fun v : U ↦ f (q, v) :=
    (hCU k hk q z).1
  have houter : Summable fun q : Quotient (rightCosetSetoid (cuspStab Γ)) ↦ ∑' v : U, f (q, v) := by
    let S : Set (Quotient (rightCosetSetoid (cuspStab Γ))) := {⟦1⟧}
    have _ : Finite S := Set.finite_singleton _
    have hS_fin : Summable fun q : S ↦ ∑' v : U, f (q.1, v) := Summable.of_finite
    let emb : (Sᶜ : Set (Quotient (rightCosetSetoid (cuspStab Γ)))) →
        {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} := fun q ↦ ⟨q.1, q.2⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (congrArg Subtype.val h)
    have hS_compl : Summable fun q : (Sᶜ : Set _) ↦ ∑' v : U, f (q.1, v) :=
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun q ↦ by
          have h := hu_bd (emb q) (fun w ↦ (z w : ℂ)) hmem
          rw [hofC] at h
          exact h)
        (hu_sum.comp_injective hemb_inj)
    exact (summable_subtype_and_compl (s := S)).mp ⟨hS_fin, hS_compl⟩
  have hprod : Summable f :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hf_fib, houter⟩
  exact (hprod.comp_injective (Equiv.prodComm U _).injective).congr fun ⟨_, _⟩ ↦ rfl

/-- Identification `poincareSeries = ∑' x : cuspStabUnip Γ \ Γ, poincareTermQuot ... x z` and
splitting `poincareSeries = (∑' u : U, eF (u * ν) z) + poincareRem`. -/
theorem poincareSeries_eq_tsum_unip_and_split (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν)
    (z : HilbertHalfSpace F) :
    Summable (fun x : Quotient (rightCosetSetoid (cuspStabUnip Γ)) ↦
        poincareTermQuot E k hk ν hνL x z) ∧
    poincareSeries E k hk ν hνL z =
      (∑' x : Quotient (rightCosetSetoid (cuspStabUnip Γ)), poincareTermQuot E k hk ν hνL x z) ∧
    poincareSeries E k hk ν hνL z =
      (∑' u : U, eF (((u.1 : 𝓞 F) : F) * ν) z) + poincareRem E k hk ν hνL z := by
  have hnorm_prod := summable_norm_poincareTermQuot_prod E hg hk hk6 hνL hν_pos z
  have hsum_prod : Summable fun p : U × Quotient (rightCosetSetoid (cuspStab Γ)) ↦
      poincareTermQuot E k hk ν hνL (cosetFiberEquiv E p) z := hnorm_prod.of_norm
  have hsum_unip : Summable fun x : Quotient (rightCosetSetoid (cuspStabUnip Γ)) ↦
      poincareTermQuot E k hk ν hνL x z :=
    (Equiv.summable_iff (cosetFiberEquiv E)).mp hsum_prod
  have hswap : Summable fun p : Quotient (rightCosetSetoid (cuspStab Γ)) × U ↦
      poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (p.2, p.1)) z :=
    (hsum_prod.comp_injective (Equiv.prodComm _ U).injective).congr fun ⟨_, _⟩ ↦ rfl
  have hnorm_swap : Summable fun p : Quotient (rightCosetSetoid (cuspStab Γ)) × U ↦
      ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (p.2, p.1)) z‖ :=
    (hnorm_prod.comp_injective (Equiv.prodComm _ U).injective).congr fun ⟨_, _⟩ ↦ rfl
  have htsum_eq : poincareSeries E k hk ν hνL z =
      ∑' x : Quotient (rightCosetSetoid (cuspStabUnip Γ)), poincareTermQuot E k hk ν hνL x z := by
    rw [← Equiv.tsum_eq (cosetFiberEquiv E), ← Equiv.tsum_eq (Equiv.prodComm _ U)]
    have hcongr : (∑' p : Quotient (rightCosetSetoid (cuspStab Γ)) × U,
          poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (Equiv.prodComm _ U p)) z) =
        ∑' p : Quotient (rightCosetSetoid (cuspStab Γ)) × U,
          poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (p.2, p.1)) z :=
      tsum_congr fun ⟨_, _⟩ ↦ rfl
    rw [hcongr, hswap.tsum_prod' (fun q ↦
        (hnorm_prod.comp_injective (fun u₁ u₂ h ↦ by simpa using h :
          Function.Injective fun u : U ↦ (u, q))).of_norm)]
    rfl
  have houter_sum : Summable fun q : Quotient (rightCosetSetoid (cuspStab Γ)) ↦
      poincareFiber E k hk ν hνL q z :=
    Summable.of_norm_bounded ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_swap).2
      fun q ↦ norm_tsum_le_tsum_norm (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hnorm_swap).1 q)
  have hsplit : poincareSeries E k hk ν hνL z =
      poincareFiber E k hk ν hνL ⟦1⟧ z + poincareRem E k hk ν hνL z := by
    unfold poincareSeries poincareRem
    rw [houter_sum.tsum_eq_add_tsum_ite ⟦1⟧]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := {q | q ≠ ⟦1⟧})]
    · exact tsum_congr fun q ↦ ite_eq_right q.2
    · intro q hq; rintro rfl; simp at hq
  rw [poincareFiber_one] at hsplit
  exact ⟨hsum_unip, htsum_eq, hsplit⟩

/-- Weight-`k` `Γ`-modularity of `poincareSeries`. -/
theorem slash_poincareSeries (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) :
    slash k γ (poincareSeries E k hk ν hνL) = poincareSeries E k hk ν hνL := by
  ext z
  let γ' : Γ := ⟨γ, hγ⟩
  have h1 := poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos (γ • z)
  have h2 := poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z
  unfold slash
  rw [h1.2.1, h2.2.1, ← tsum_mul_left]
  let mulR : Quotient (rightCosetSetoid (cuspStabUnip Γ)) ≃
      Quotient (rightCosetSetoid (cuspStabUnip Γ)) :=
    { toFun := Quotient.lift (fun α : Γ ↦ ⟦α * γ'⟧) fun α₁ α₂ hrel ↦ Quotient.sound <| by
        change (α₁ * γ') * (α₂ * γ')⁻¹ ∈ cuspStabUnip Γ
        have hrel' : α₁ * α₂⁻¹ ∈ cuspStabUnip Γ := hrel
        simpa [mul_assoc] using hrel'
      invFun := Quotient.lift (fun α : Γ ↦ ⟦α * γ'⁻¹⟧) fun α₁ α₂ hrel ↦ Quotient.sound <| by
        change (α₁ * γ'⁻¹) * (α₂ * γ'⁻¹)⁻¹ ∈ cuspStabUnip Γ
        have hrel' : α₁ * α₂⁻¹ ∈ cuspStabUnip Γ := hrel
        simpa [mul_assoc] using hrel'
      left_inv := fun x ↦ by
        obtain ⟨α, rfl⟩ := Quotient.exists_rep x
        change ⟦α * γ' * γ'⁻¹⟧ = ⟦α⟧; simp
      right_inv := fun x ↦ by
        obtain ⟨α, rfl⟩ := Quotient.exists_rep x
        change ⟦α * γ'⁻¹ * γ'⟧ = ⟦α⟧; simp }
  conv_rhs => rw [← Equiv.tsum_eq mulR]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨α, rfl⟩ := Quotient.exists_rep x
  change automorphyFactor k γ z * slash k α.1 (eF ν) (γ • z) = slash k (α * γ').1 (eF ν) z
  rw [Subgroup.coe_mul, slash_mul k (E.hΓ_pos α.2) (E.hΓ_pos hγ)]
  rfl

end WithStabilizer

end PoincareConvergence

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
