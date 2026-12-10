module

public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitMajorant
import Lib.HilbertModularForms.Eisenstein.Analytic.XiContinuedBounds
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphy
import Mathlib.Tactic.TypeStar

/-!
# Orbit-balanced summable majorants for `archFourierCont` and `partialEisNonconstCont`

Establishes uniform summable majorants `exists_summable_bound_archFourierCont` and
`exists_summable_bound_archFourierCont_zero` via `exists_balanced_orbit_majorant`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Uniform summable majorant for `archFourierCont` on compact `s`-sets in `{Re s > -1/2}`. -/
theorem exists_summable_bound_archFourierCont {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {σ₀ R : ℝ} (hσ₀ : -(1 / 2 : ℝ) < σ₀) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    ∃ M : Quotient (MulAction.orbitRel U F) ×
        {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} → ℝ,
      Summable M ∧
      ∀ (s : ℂ) (q : Quotient (MulAction.orbitRel U F))
        (t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}),
        σ₀ ≤ s.re → ‖s‖ ≤ R →
        (Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)) →
        t.1 ≠ 0 → ‖archFourierCont k s (Quotient.out q) t.1 z‖ ≤ M (q, t) := by
  let _ : MulAction U F := diagUnitActionF U; classical
  let _ := hUk
  obtain ⟨C_xi, hC_xi, hxi_bd⟩ := norm_xiContinued_le hk hσ₀ (R := R)
  let g : ℕ := Fintype.card (InfinitePlace F)
  let y_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  let y_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  have hy_min : 0 < y_min := (Finset.lt_inf'_iff _).mpr fun w _ ↦ (z w).im_pos
  let A_min : ℝ := 1 - (k : ℝ) - 2 * max 0 R
  let A_max : ℝ := max 0 (1 - (k : ℝ) - 2 * σ₀)
  have hAmin_nonpos : A_min ≤ 0 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [A_min]; linarith [le_max_left (0 : ℝ) R]
  let N : ℕ := k.toNat + ⌈R⌉₊ + 2
  obtain ⟨I₁, L₂dual, ε_q, M0, c_u, hc_u, hM0, hM0_bd⟩ :=
    exists_balanced_orbit_majorant U hU L₁ L₂ u₀ hU1 (by positivity : 0 < 2 * Real.pi) hy_min
      (add_nonneg (le_max_left 0 (1 - (k : ℝ) - 2 * σ₀)) (Nat.cast_nonneg N)) (add_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg g))
  let c_t : ℝ := (FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hct : 0 < c_t := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero L₂dual))))
  let C_fac : ℝ := (C_xi * ((c_u * y_min) ^ A_min + (max 1 y_max) ^ A_max) * (1 + (c_u * y_min)⁻¹ * c_t⁻¹) * (1 + y_max) ^ N) ^ g
  have hy_max : 0 < y_max := hy_min.trans_le ((Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary _))).trans (Finset.le_sup' (fun v ↦ (z v).im) (Finset.mem_univ _)))
  have hC_fac_nn : 0 ≤ C_fac := by dsimp [C_fac]; positivity
  refine ⟨fun p ↦ C_fac * M0 p, hM0.mul_left _, fun s q t hsre hsR hq ht0 ↦ ?_⟩
  obtain ⟨_, hu'0, ht'_mem, ht'0, hcu_w, hM0_le⟩ := hM0_bd q t hq.1 hq.2 ht0
  let u' : F := ((ε_q q).1 : 𝓞 F) * Quotient.out q
  let t' : F := (((ε_q q)⁻¹).1 : 𝓞 F) * t.1
  have hsre_le : s.re ≤ max 0 R := (Complex.abs_re_le_norm s).trans hsR |>.trans' (le_abs_self _) |>.trans (le_max_right _ _)
  have hα_bd : A_min ≤ 1 - (k : ℝ) - 2 * s.re ∧ 1 - (k : ℝ) - 2 * s.re ≤ A_max :=
    ⟨by dsimp [A_min]; linarith, (by linarith : 1 - (k : ℝ) - 2 * s.re ≤ 1 - (k : ℝ) - 2 * σ₀).trans (le_max_right _ _)⟩
  rw [(norm_archFourierCont_unit_smul k s (ε_q q).1 hq.1 ht0 z).symm, norm_archFourierCont_eq]
  change (∏ w : InfinitePlace F, ‖xiContinued k s (realEmb w u' * (z w).im) (realEmb w t')‖) ≤ C_fac * M0 (q, t)
  have hterm : ∀ w : InfinitePlace F, ‖xiContinued k s (realEmb w u' * (z w).im) (realEmb w t')‖ ≤
      (C_xi * ((c_u * y_min) ^ A_min + (max 1 y_max) ^ A_max) * (1 + (c_u * y_min)⁻¹ * c_t⁻¹) * (1 + y_max) ^ N) *
        (1 + |realEmb w u'|) ^ (A_max + (N : ℝ)) * ((1 + |realEmb w t'|) ^ (N : ℝ) * ∏ v : InfinitePlace F, (1 + |realEmb v t'|)) *
        Real.exp (-2 * Real.pi * (|realEmb w u'| * y_min * |realEmb w t'|)) := fun w ↦ by
    have hyw0 : realEmb w u' * (z w).im ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu'0) (z w).im_pos.ne'
    have htw0 : realEmb w t' ≠ 0 := (map_ne_zero _).mpr ht'0
    have hyw_ge : c_u * y_min ≤ |realEmb w u' * (z w).im| := by
      rw [abs_mul, abs_of_pos (z w).im_pos]; exact mul_le_mul (hcu_w w) (Finset.inf'_le _ (Finset.mem_univ w)) hy_min.le (abs_nonneg _)
    have hpow_bd : |realEmb w u' * (z w).im| ^ (1 - (k : ℝ) - 2 * s.re) ≤ ((c_u * y_min) ^ A_min + (max 1 y_max) ^ A_max) * (1 + |realEmb w u'|) ^ A_max := by
      set x := |realEmb w u' * (z w).im|
      have hx_split : x ^ (1 - (k : ℝ) - 2 * s.re) ≤ x ^ A_min + x ^ A_max := by
        rcases le_or_gt x 1 with hx1 | hx1
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hyw0) hx1 hα_bd.1) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hx1.le hα_bd.2)
      have hx_min : x ^ A_min ≤ (c_u * y_min) ^ A_min := Real.rpow_le_rpow_of_nonpos (mul_pos hc_u hy_min) hyw_ge hAmin_nonpos
      have hx_max : x ^ A_max ≤ (max 1 y_max) ^ A_max * (1 + |realEmb w u'|) ^ A_max := by
        have hle : x ≤ max 1 y_max * (1 + |realEmb w u'|) := by
          dsimp [x]; rw [abs_mul, abs_of_pos (z w).im_pos]
          calc |realEmb w u'| * (z w).im ≤ (1 + |realEmb w u'|) * max 1 y_max :=
                mul_le_mul (by linarith [abs_nonneg (realEmb w u')]) ((Finset.le_sup' (fun v ↦ (z v).im) (Finset.mem_univ w)).trans (le_max_right _ _)) (z w).im_pos.le (by positivity)
            _ = _ := mul_comm _ _
        exact (Real.rpow_le_rpow (abs_nonneg _) hle (le_max_left _ _)).trans_eq (Real.mul_rpow (by positivity) (by positivity))
      have h1u : 1 ≤ (1 + |realEmb w u'|) ^ A_max := Real.one_le_rpow (by linarith [abs_nonneg (realEmb w u')]) (le_max_left _ _)
      calc x ^ (1 - (k : ℝ) - 2 * s.re) ≤ (c_u * y_min) ^ A_min * 1 + (max 1 y_max) ^ A_max * (1 + |realEmb w u'|) ^ A_max := by linarith
        _ ≤ (c_u * y_min) ^ A_min * (1 + |realEmb w u'|) ^ A_max + (max 1 y_max) ^ A_max * (1 + |realEmb w u'|) ^ A_max :=
            add_le_add (mul_le_mul_of_nonneg_left h1u (by positivity)) le_rfl
        _ = _ := by ring
    have hinv_bd : 1 + (|realEmb w u' * (z w).im * realEmb w t'|)⁻¹ ≤ (1 + (c_u * y_min)⁻¹ * c_t⁻¹) * ∏ v : InfinitePlace F, (1 + |realEmb v t'|) := by
      have hprod_t : |realEmb w t'| * ∏ v ∈ Finset.univ.erase w, |realEmb v t'| = |(Algebra.norm ℚ t' : ℝ)| := by
        rw [Finset.mul_prod_erase Finset.univ (fun v ↦ |realEmb v t'|) (Finset.mem_univ w), prod_abs_realEmb]
      have hrest : ∏ v ∈ Finset.univ.erase w, |realEmb v t'| ≤ ∏ v : InfinitePlace F, (1 + |realEmb v t'|) := by
        calc ∏ v ∈ Finset.univ.erase w, |realEmb v t'|
            ≤ ∏ v ∈ Finset.univ.erase w, (1 + |realEmb v t'|) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by linarith
          _ ≤ (1 + |realEmb w t'|) * ∏ v ∈ Finset.univ.erase w, (1 + |realEmb v t'|) :=
              le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) (by linarith [abs_nonneg (realEmb w t')])
          _ = _ := Finset.mul_prod_erase Finset.univ (fun v ↦ 1 + |realEmb v t'|) (Finset.mem_univ w)
      have htw_inv : |realEmb w t'|⁻¹ ≤ c_t⁻¹ * ∏ v : InfinitePlace F, (1 + |realEmb v t'|) := by
        rw [inv_eq_one_div, inv_mul_eq_div, div_le_div_iff₀ (abs_pos.mpr htw0) hct, one_mul]
        calc c_t ≤ |(Algebra.norm ℚ t' : ℝ)| := absNorm_le_norm_of_mem_ideal ht'_mem ht'0
          _ = |realEmb w t'| * ∏ v ∈ Finset.univ.erase w, |realEmb v t'| := hprod_t.symm
          _ ≤ |realEmb w t'| * ∏ v : InfinitePlace F, (1 + |realEmb v t'|) := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
          _ = _ := mul_comm _ _
      have hprod_ge1 : 1 ≤ ∏ v : InfinitePlace F, (1 + |realEmb v t'|) := by
        simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : InfinitePlace F ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) fun v _ ↦ by linarith [abs_nonneg (realEmb v t')]
      have hxy : (|realEmb w u' * (z w).im * realEmb w t'|)⁻¹ ≤ (c_u * y_min)⁻¹ * (c_t⁻¹ * ∏ v, (1 + |realEmb v t'|)) := by
        rw [abs_mul, mul_inv]; exact mul_le_mul (inv_anti₀ (mul_pos hc_u hy_min) hyw_ge) htw_inv (by positivity) (by positivity)
      linarith
    have hpoly_bd : (1 + |realEmb w u' * (z w).im * realEmb w t'|) ^ N ≤
        (1 + y_max) ^ N * (1 + |realEmb w u'|) ^ (N : ℝ) * (1 + |realEmb w t'|) ^ (N : ℝ) := by
      have hyw : (z w).im ≤ y_max := Finset.le_sup' (fun v ↦ (z v).im) (Finset.mem_univ w)
      have hyw_pos : 0 < (z w).im := (z w).im_pos
      have h1 : 1 + |realEmb w u' * (z w).im * realEmb w t'| ≤ (1 + y_max) * (1 + |realEmb w u'|) * (1 + |realEmb w t'|) := by
        rw [abs_mul, abs_mul, abs_of_pos hyw_pos]
        have ha : |realEmb w u'| * (z w).im ≤ y_max * |realEmb w u'| := by nlinarith [abs_nonneg (realEmb w u')]
        have hb : 1 + y_max * |realEmb w u'| ≤ (1 + y_max) * (1 + |realEmb w u'|) := by nlinarith [hyw_pos.le, hyw, abs_nonneg (realEmb w u')]
        calc 1 + |realEmb w u'| * (z w).im * |realEmb w t'| ≤ 1 + (y_max * |realEmb w u'|) * |realEmb w t'| := by gcongr
          _ ≤ (1 + y_max * |realEmb w u'|) * (1 + |realEmb w t'|) := by nlinarith [hyw_pos.le, hyw, abs_nonneg (realEmb w u'), abs_nonneg (realEmb w t')]
          _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
      have h2 := pow_le_pow_left₀ (by positivity) h1 N
      rwa [mul_pow, mul_pow, ← Real.rpow_natCast (1 + |realEmb w u'|) N, ← Real.rpow_natCast (1 + |realEmb w t'|) N] at h2
    have hexp_w : Real.exp (-2 * Real.pi * |realEmb w u' * (z w).im * realEmb w t'|) ≤
        Real.exp (-2 * Real.pi * (|realEmb w u'| * y_min * |realEmb w t'|)) := by
      rw [Real.exp_le_exp, abs_mul, abs_mul, abs_of_pos (z w).im_pos]
      have hyw : y_min ≤ (z w).im := Finset.inf'_le _ (Finset.mem_univ w)
      have hmul : |realEmb w u'| * y_min * |realEmb w t'| ≤ |realEmb w u'| * (z w).im * |realEmb w t'| := by gcongr
      nlinarith [Real.pi_pos]
    refine (hxi_bd s _ _ hsre hsR hyw0 htw0).trans ?_
    calc C_xi * |realEmb w u' * (z w).im| ^ (1 - (k : ℝ) - 2 * s.re) * _ * _ * _
        ≤ C_xi * (((c_u * y_min) ^ A_min + (max 1 y_max) ^ A_max) * (1 + |realEmb w u'|) ^ A_max) *
            ((1 + (c_u * y_min)⁻¹ * c_t⁻¹) * ∏ v, (1 + |realEmb v t'|)) *
            ((1 + y_max) ^ N * (1 + |realEmb w u'|) ^ (N : ℝ) * (1 + |realEmb w t'|) ^ (N : ℝ)) *
            Real.exp (-2 * Real.pi * (|realEmb w u'| * y_min * |realEmb w t'|)) := by gcongr
      _ = _ := by
          rw [show (1 + |realEmb w u'|) ^ (A_max + (N : ℝ)) = (1 + |realEmb w u'|) ^ A_max * (1 + |realEmb w u'|) ^ (N : ℝ)
            from Real.rpow_add (by positivity) A_max (N : ℝ)]
          ring
  calc ∏ w, ‖xiContinued k s (realEmb w u' * (z w).im) (realEmb w t')‖
      ≤ ∏ w, _ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hterm w
    _ = C_fac * ((∏ w, (1 + |realEmb w u'|) ^ (A_max + (N : ℝ))) * (∏ w, (1 + |realEmb w t'|) ^ ((N : ℝ) + (g : ℝ))) *
          Real.exp (-(2 * Real.pi) * ∑ w, |realEmb w u'| * y_min * |realEmb w t'|)) := by
        have hpg : (∏ w, (1 + |realEmb w t'|) ^ (N : ℝ)) * (∏ w, (1 + |realEmb w t'|)) ^ g = ∏ w, (1 + |realEmb w t'|) ^ ((N : ℝ) + (g : ℝ)) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun w _ ↦ by rw [← Real.rpow_natCast (1 + |realEmb w t'|) g, ← Real.rpow_add (by positivity)]
        have hexp_eq : (∏ w : InfinitePlace F, Real.exp (-2 * Real.pi * (|realEmb w u'| * y_min * |realEmb w t'|))) =
            Real.exp (-(2 * Real.pi) * ∑ w : InfinitePlace F, |realEmb w u'| * y_min * |realEmb w t'|) := by
          rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; ring
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [hexp_eq, ← hpg]; dsimp [C_fac, g]; simp_rw [mul_pow]; ring
    _ ≤ C_fac * M0 (q, t) := mul_le_mul_of_nonneg_left hM0_le hC_fac_nn

/-- Uniform summable majorant with exponential cusp decay for `archFourierCont` at `s = 0`. -/
theorem exists_summable_bound_archFourierCont_zero {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    ∃ M : Quotient (MulAction.orbitRel U F) ×
        {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} → ℝ,
      Summable M ∧
      ∃ c > 0, ∀ (z : HilbertHalfSpace F) (q : Quotient (MulAction.orbitRel U F))
        (t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}),
        (∀ w, y₀ ≤ (z w).im) →
        (Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)) →
        t.1 ≠ 0 →
        ‖archFourierCont k 0 (Quotient.out q) t.1 z‖ ≤
          M (q, t) * Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)) := by
  let _ : MulAction U F := diagUnitActionF U; classical
  let _ := hUk
  let g : ℕ := Fintype.card (InfinitePlace F); have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
  have hGam_ne : Complex.Gamma (k : ℂ) ≠ 0 := by
    rw [show (k : ℂ) = ((k.toNat - 1 : ℕ) : ℂ) + 1 by exact_mod_cast (by omega : k = ↑(k.toNat - 1) + 1),
      Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let K₀ : ℝ := (2 * Real.pi) ^ k / ‖Complex.Gamma (k : ℂ)‖
  have hK₀ : 0 < K₀ := div_pos (zpow_pos (by positivity) _) (norm_pos_iff.mpr hGam_ne)
  let Et : ℝ := (k : ℝ) - 1
  have hEt : 0 ≤ Et := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [Et]; linarith
  obtain ⟨I₁, L₂dual, ε_q, M0, _, _, hM0, hM0_bd⟩ :=
    exists_balanced_orbit_majorant U hU L₁ L₂ u₀ hU1 Real.pi_pos hy₀ le_rfl hEt
  have hI1pos : (0 : ℝ) < (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I₁))))
  have hL2pos : (0 : ℝ) < (FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero L₂dual))))
  let c : ℝ := Real.pi * (g : ℝ) * ((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ ((g : ℝ)⁻¹) *
    ((FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ ((g : ℝ)⁻¹)
  have hc : 0 < c := mul_pos (mul_pos (mul_pos Real.pi_pos hgpos) (Real.rpow_pos_of_pos hI1pos _)) (Real.rpow_pos_of_pos hL2pos _)
  refine ⟨fun p ↦ K₀ ^ g * M0 p, hM0.mul_left _, c, hc, fun z q t hz hq ht0 ↦ ?_⟩
  obtain ⟨hu'_mem, hu'0, ht'_mem, ht'0, _, hM0_le⟩ := hM0_bd q t hq.1 hq.2 ht0
  let u' : F := ((ε_q q).1 : 𝓞 F) * Quotient.out q
  let t' : F := (((ε_q q)⁻¹).1 : 𝓞 F) * t.1
  rw [(norm_archFourierCont_unit_smul k 0 (ε_q q).1 hq.1 ht0 z).symm, norm_archFourierCont_eq]
  change (∏ w : InfinitePlace F, ‖xiContinued k 0 (realEmb w u' * (z w).im) (realEmb w t')‖) ≤
    (K₀ ^ g * M0 (q, t)) * Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^ ((g : ℝ)⁻¹))
  have hterm : ∀ w : InfinitePlace F, ‖xiContinued k 0 (realEmb w u' * (z w).im) (realEmb w t')‖ ≤
      K₀ * (1 + |realEmb w t'|) ^ Et * Real.exp (-2 * Real.pi * (|realEmb w u'| * (z w).im * |realEmb w t'|)) := by
    intro w
    have hyw : realEmb w u' * (z w).im ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu'0) (z w).im_pos.ne'
    have htw : realEmb w t' ≠ 0 := (map_ne_zero _).mpr ht'0
    rcases lt_or_gt_of_ne (mul_ne_zero hyw htw) with hneg | hpos
    · rw [xiContinued_at_zero_neg hk hyw hneg, norm_zero]
      exact mul_nonneg (mul_nonneg hK₀.le (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
    · rw [xiContinued_at_zero_pos hk hyw hpos, norm_mul, norm_mul, norm_div, norm_mul, norm_zpow, norm_zpow,
        Complex.norm_real, Real.norm_eq_abs, abs_abs, Complex.norm_exp,
        show ‖if 0 < realEmb w u' * (z w).im then (1 : ℂ) else (-1 : ℂ) ^ k‖ = 1 by split_ifs <;> simp, one_mul,
        show ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi by
          rw [show -2 * (Real.pi : ℂ) * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [Real.pi_pos])]
          ring,
        show (-2 * (Real.pi : ℂ) * ((|realEmb w u' * (z w).im * realEmb w t'| : ℝ) : ℂ)).re =
          -2 * Real.pi * (|realEmb w u'| * (z w).im * |realEmb w t'|) by
          simp [abs_mul, abs_of_pos (z w).im_pos]]
      have ht_pow : |realEmb w t'| ^ (k - 1) ≤ (1 + |realEmb w t'|) ^ Et := by
        rw [← Real.rpow_intCast |realEmb w t'| (k - 1)]; push_cast; exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) hEt
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow hK₀.le) (Real.exp_pos _).le
  have hS1 : ∑ w, |realEmb w u'| * y₀ * |realEmb w t'| ≤ ∑ w, |realEmb w u'| * (z w).im * |realEmb w t'| :=
    Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz w) (abs_nonneg _)) (abs_nonneg _)
  have hS2 : c * (∏ w : InfinitePlace F, (z w).im) ^ ((g : ℝ)⁻¹) ≤ Real.pi * ∑ w, |realEmb w u'| * (z w).im * |realEmb w t'| := by
    have ham := am_gm_infinitePlace (fun w ↦ |realEmb w u'| * (z w).im * |realEmb w t'|)
      (fun w ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (z w).im_pos.le) (abs_nonneg _))
    simp_rw [Finset.prod_mul_distrib, prod_abs_realEmb] at ham
    rw [one_div, Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun w _ ↦ (z w).im_pos.le)] at ham
    have hu_n := Real.rpow_le_rpow hI1pos.le (absNorm_le_norm_of_mem_ideal hu'_mem hu'0) (by positivity : 0 ≤ (g : ℝ)⁻¹)
    have ht_n := Real.rpow_le_rpow hL2pos.le (absNorm_le_norm_of_mem_ideal ht'_mem ht'0) (by positivity : 0 ≤ (g : ℝ)⁻¹)
    calc c * (∏ w, (z w).im) ^ ((g : ℝ)⁻¹)
        = Real.pi * ((g : ℝ) * (((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ ((g : ℝ)⁻¹) *
            (∏ w, (z w).im) ^ ((g : ℝ)⁻¹) * ((FractionalIdeal.absNorm (L₂dual : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ ((g : ℝ)⁻¹))) := by dsimp [c]; ring
      _ ≤ Real.pi * ((g : ℝ) * (|(Algebra.norm ℚ u' : ℝ)| ^ ((g : ℝ)⁻¹) * (∏ w, (z w).im) ^ ((g : ℝ)⁻¹) * |(Algebra.norm ℚ t' : ℝ)| ^ ((g : ℝ)⁻¹))) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left ham Real.pi_pos.le
  let S := ∑ w : InfinitePlace F, |realEmb w u'| * (z w).im * |realEmb w t'|
  have hexp1 : Real.exp (-Real.pi * S) ≤ Real.exp (-Real.pi * ∑ w, |realEmb w u'| * y₀ * |realEmb w t'|) :=
    Real.exp_le_exp.mpr (by dsimp [S]; nlinarith [hS1, Real.pi_pos])
  have hexp2 : Real.exp (-Real.pi * S) ≤ Real.exp (-c * (∏ w, (z w).im) ^ ((g : ℝ)⁻¹)) :=
    Real.exp_le_exp.mpr (by dsimp [S]; linarith [hS2])
  calc ∏ w, ‖xiContinued k 0 (realEmb w u' * (z w).im) (realEmb w t')‖
      ≤ ∏ w, _ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hterm w
    _ = K₀ ^ g * ((∏ w, (1 + |realEmb w t'|) ^ Et) * Real.exp (-Real.pi * S)) * Real.exp (-Real.pi * S) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.mul_sum]
        rw [mul_assoc (K₀ ^ g), mul_assoc (K₀ ^ g), mul_assoc (∏ x, (1 + |realEmb x t'|) ^ Et), ← Real.exp_add]
        congr 3; dsimp [S]; ring
    _ ≤ K₀ ^ g * ((∏ w, (1 + |realEmb w u'|) ^ (0 : ℝ)) * (∏ w, (1 + |realEmb w t'|) ^ Et) *
          Real.exp (-Real.pi * ∑ w, |realEmb w u'| * y₀ * |realEmb w t'|)) * Real.exp (-c * (∏ w, (z w).im) ^ ((g : ℝ)⁻¹)) := by
        have h1u : ∏ w : InfinitePlace F, (1 + |realEmb w u'|) ^ (0 : ℝ) = 1 := by simp
        rw [h1u, one_mul]; gcongr
    _ ≤ (K₀ ^ g * M0 (q, t)) * Real.exp (-c * (∏ w, (z w).im) ^ ((g : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_le (pow_nonneg hK₀.le _)) (Real.exp_pos _).le

end Lib.HilbertModularForms
