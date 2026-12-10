module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.BesselIntegralProps
import Lib.HilbertGalois.Rational.PoincareProps
import Lib.HilbertGalois.Rational.ResidueIntegral
import Lib.HilbertGalois.Rational.TsumHolomorphic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier expansion and holomorphy of level-`N` Poincaré series

* `poincareSeries_eq_tsum_fourier`: exact `q`-expansion
  `poincareSeries k N χ n τ = ∑' m, poincareFourierCoeff k N χ n (m + 1) * e((m + 1) τ)`
  via splitting `PoincareRow N` into `(0, 1)` plus `c = N (a + 1)`, `d = d₀ + c q`, applying
  1D `AddCircle` Fourier expansion (`hasSum_fourier_series_of_summable`), and evaluating the
  unfolded `ℝ`-integral by `besselIntegralAt_eq_besselIntegral` + `besselIntegral_eq_zero_of_nonpos`.
* `differentiableOn_poincareSeries`: holomorphy of `poincareSeries k N χ n` on `{Im τ > 0}`
  from its `q`-expansion and `norm_poincareFourierCoeff_le`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped Matrix MatrixGroups

namespace Lib.HilbertGalois.Rational

private lemma norm_cexp_two_pi_I_mul (n : ℕ) (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * τ)‖ = Real.exp (-2 * Real.pi * (n : ℝ) * τ.im) := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]
private lemma linear_pos_ne_zero {c : ℕ} (hc : 0 < c) (d : ℤ) (τ : UpperHalfPlane) : (c : ℂ) * (τ : ℂ) + (d : ℂ) ≠ 0 :=
  fun h ↦ (mul_pos (Nat.cast_pos.mpr hc) τ.im_pos).ne' (by simpa using congr_arg Complex.im h)
private def unitOfIntCoprime {c : ℕ} (d : ℤ) (hcop : IsCoprime (c : ℤ) d) : (ZMod c)ˣ :=
  have hab : d * Int.gcdA d (c : ℤ) + (c : ℤ) * Int.gcdB d (c : ℤ) = 1 :=
    (by have h := Int.gcd_eq_gcd_ab d (c : ℤ); rw [Int.isCoprime_iff_gcd_eq_one.mp hcop.symm, Nat.cast_one] at h; exact h.symm)
  have h1 : (d : ZMod c) * (Int.gcdA d (c : ℤ) : ZMod c) = 1 := by simpa [Int.cast_add, Int.cast_mul, ZMod.natCast_self] using congr_arg ((↑) : ℤ → ZMod c) hab
  ⟨(d : ZMod c), (Int.gcdA d (c : ℤ) : ZMod c), h1, mul_comm (d : ZMod c) _ ▸ h1⟩
private lemma poincareMatrix_smul_eq {N : ℕ} (p : PoincareRow N) (hp : 0 < p.1.1) (τ : UpperHalfPlane) :
    ((poincareMatrix p • τ : UpperHalfPlane) : ℂ) = (Int.gcdA p.1.2 (p.1.1 : ℤ) : ℂ) / (p.1.1 : ℂ) - 1 / ((p.1.1 : ℂ) * ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ))) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hm : ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ)) = !![Int.gcdA p.1.2 (p.1.1 : ℤ), -Int.gcdB p.1.2 (p.1.1 : ℤ); (p.1.1 : ℤ), p.1.2] := by simp [poincareMatrix, hp.ne']
  have h00 : (poincareMatrix p 0 0 : ℂ) = Int.gcdA p.1.2 (p.1.1 : ℤ) := by exact_mod_cast congr_fun (congr_fun hm 0) 0
  have h01 : (poincareMatrix p 0 1 : ℂ) = -Int.gcdB p.1.2 (p.1.1 : ℤ) := by exact_mod_cast congr_fun (congr_fun hm 0) 1
  have h10 : (poincareMatrix p 1 0 : ℂ) = p.1.1 := by exact_mod_cast congr_fun (congr_fun hm 1) 0
  have h11 : (poincareMatrix p 1 1 : ℂ) = p.1.2 := by exact_mod_cast congr_fun (congr_fun hm 1) 1
  have hcop : IsCoprime (p.1.1 : ℤ) p.1.2 := (p.2.resolve_left fun h0 ↦ hp.ne' h0.1).2.2
  have hab : (p.1.2 : ℂ) * Int.gcdA p.1.2 (p.1.1 : ℤ) + (p.1.1 : ℂ) * Int.gcdB p.1.2 (p.1.1 : ℤ) = 1 :=
    (by have h := Int.gcd_eq_gcd_ab p.1.2 (p.1.1 : ℤ); rw [Int.isCoprime_iff_gcd_eq_one.mp hcop.symm, Nat.cast_one] at h; exact_mod_cast h.symm)
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast, h00, h01, h10, h11]
  rw [show (Int.gcdA p.1.2 (p.1.1 : ℤ) : ℂ) * (τ : ℂ) + -(Int.gcdB p.1.2 (p.1.1 : ℤ) : ℂ) =
      ((Int.gcdA p.1.2 (p.1.1 : ℤ) : ℂ) * ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)) - 1) / (p.1.1 : ℂ) by rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')]; linear_combination -hab,
    div_div, sub_div, mul_div_mul_right _ _ (linear_pos_ne_zero hp p.1.2 τ)]
private lemma im_poincareMatrix_smul {N : ℕ} (p : PoincareRow N) (hp : 0 < p.1.1) (τ : UpperHalfPlane) :
    (poincareMatrix p • τ).im = τ.im / Complex.normSq ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)) := by
  have him := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ (poincareMatrix p)) τ
  change (poincareMatrix p • τ).im = _; rw [MulAction.compHom_smul_def, him]
  have hm : ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ)) = !![Int.gcdA p.1.2 (p.1.1 : ℤ), -Int.gcdB p.1.2 (p.1.1 : ℤ); (p.1.1 : ℤ), p.1.2] := by simp [poincareMatrix, hp.ne']
  have h10 : ((poincareMatrix p 1 0 : ℤ) : ℂ) = p.1.1 := by exact_mod_cast congr_fun (congr_fun hm 1) 0
  have h11 : ((poincareMatrix p 1 1 : ℤ) : ℂ) = p.1.2 := by exact_mod_cast congr_fun (congr_fun hm 1) 1
  simp [UpperHalfPlane.denom, algebraMap_int_eq, h10, h11]
private lemma star_dirichletChar_unit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    starRingEnd ℂ (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod N)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hpow, norm_one])
  exact mul_right_cancel₀ (MulChar.apply_ne_zero_iff.mpr u.isUnit)
    ((by rw [mul_comm, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow] : starRingEnd ℂ (χ (u : ZMod N)) * χ (u : ZMod N) = 1).trans
      (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]))
private lemma poincareTerm_norm_le_on {k N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) {y M : ℝ} (hy : 0 < y) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : { p : PoincareRow N // 0 < p.1.1 }) (x : ℝ), |x| ≤ M →
      ‖poincareTerm k N (⇑χ) n p.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩‖ ≤ C * ‖poincareTerm k N (⇑χ) n p.1 ⟨(y : ℂ) * Complex.I, by simp [hy]⟩‖ := by
  let δ : ℝ := min (1 / 4 : ℝ) (y ^ 2 / (4 * M ^ 2 + y ^ 2)); have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨(Real.sqrt δ) ^ (-(k : ℤ)) * Real.exp (2 * Real.pi * (n : ℝ) / y), by positivity, fun p x hx ↦ ?_⟩
  let τx : UpperHalfPlane := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩; let τ0 : UpperHalfPlane := ⟨(y : ℂ) * Complex.I, by simp [hy]⟩
  let c : ℝ := (p.1.1.1 : ℝ); let d : ℝ := (p.1.1.2 : ℝ)
  have hns_le : δ * Complex.normSq ((p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)) ≤ Complex.normSq ((p.1.1.1 : ℂ) * (τx : ℂ) + (p.1.1.2 : ℂ)) := by
    rw [show Complex.normSq ((p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)) = d ^ 2 + c ^ 2 * y ^ 2 by simp [τ0, Complex.normSq_apply, c, d]; ring,
      show Complex.normSq ((p.1.1.1 : ℂ) * (τx : ℂ) + (p.1.1.2 : ℂ)) = (c * x + d) ^ 2 + c ^ 2 * y ^ 2 by simp [τx, Complex.normSq_apply, c, d]; ring]
    by_cases hcx : |c * x| ≤ |d| / 2
    · have hcd : |d| / 2 ≤ |c * x + d| := by have := abs_sub_abs_le_abs_sub d (-(c * x)); rw [abs_neg, sub_neg_eq_add, add_comm] at this; linarith
      have hsq : d ^ 2 / 4 ≤ (c * x + d) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcd) (add_nonneg (abs_nonneg (c * x + d)) (by positivity : 0 ≤ |d| / 2)), sq_abs (c * x + d), sq_abs d]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by linarith [sq_nonneg (c * y)])
    · have hcx_le : |c * x| ≤ c * M := by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      have hd_sq : d ^ 2 ≤ 4 * c ^ 2 * M ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [not_le.mp hcx] : |d| ≤ 2 * (c * M))) (add_nonneg (by positivity : 0 ≤ 2 * (c * M)) (abs_nonneg d)), sq_abs d]
      have hden_pos : 0 < 4 * M ^ 2 + y ^ 2 := by positivity
      calc δ * (d ^ 2 + c ^ 2 * y ^ 2) ≤ (y ^ 2 / (4 * M ^ 2 + y ^ 2)) * (c ^ 2 * (4 * M ^ 2 + y ^ 2)) :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = c ^ 2 * y ^ 2 := by field_simp [hden_pos.ne']
        _ ≤ (c * x + d) ^ 2 + c ^ 2 * y ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hnorm_den : Real.sqrt δ * ‖(p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)‖ ≤ ‖(p.1.1.1 : ℂ) * (τx : ℂ) + (p.1.1.2 : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Real.sqrt_mul hδ.le, ← Real.sqrt_sq (norm_nonneg ((p.1.1.1 : ℂ) * (τx : ℂ) + (p.1.1.2 : ℂ))), ← Complex.normSq_eq_norm_sq]; exact Real.sqrt_le_sqrt hns_le
  have hpos0 : 0 < ‖(p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)‖ := norm_pos_iff.mpr (linear_pos_ne_zero p.2 p.1.1.2 τ0)
  have hzpow_le : ‖(p.1.1.1 : ℂ) * (τx : ℂ) + (p.1.1.2 : ℂ)‖ ^ (-(k : ℤ)) ≤ (Real.sqrt δ) ^ (-(k : ℤ)) * ‖(p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)‖ ^ (-(k : ℤ)) := by
    rw [← mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact inv_anti₀ (pow_pos (by positivity) k) (pow_le_pow_left₀ (by positivity) hnorm_den k)
  have him0_le : (poincareMatrix p.1 • τ0).im ≤ 1 / y := by
    rw [im_poincareMatrix_smul p.1 p.2 τ0, div_le_div_iff₀ (Complex.normSq_pos.mpr (linear_pos_ne_zero p.2 p.1.1.2 τ0)) hy]
    have hns0 : c ^ 2 * y ^ 2 ≤ Complex.normSq ((p.1.1.1 : ℂ) * (τ0 : ℂ) + (p.1.1.2 : ℂ)) := by simp [τ0, Complex.normSq_apply, c]; nlinarith
    simpa [τ0, sq] using (le_mul_of_one_le_left (sq_nonneg y) (one_le_pow₀ (Nat.one_le_cast.mpr p.2 : (1 : ℝ) ≤ c))).trans hns0
  have hexp_cmp : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p.1 • τx : UpperHalfPlane) : ℂ))‖ ≤
      Real.exp (2 * Real.pi * (n : ℝ) / y) * ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p.1 • τ0 : UpperHalfPlane) : ℂ))‖ := by
    rw [norm_cexp_two_pi_I_mul, norm_cexp_two_pi_I_mul, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ 2 * Real.pi * (n : ℝ) * (poincareMatrix p.1 • τx).im := mul_nonneg (by positivity) (poincareMatrix p.1 • τx).im_pos.le
    have := mul_le_mul_of_nonneg_left him0_le (show 0 ≤ 2 * Real.pi * (n : ℝ) by positivity); linarith [show 2 * Real.pi * (n : ℝ) * (1 / y) = 2 * Real.pi * (n : ℝ) / y by ring]
  simp only [poincareTerm, norm_mul, norm_zpow, Complex.norm_conj]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hzpow_le (norm_nonneg _)) hexp_cmp (norm_nonneg _) (by positivity)).trans_eq (by ring)
private def poincareRowShiftEquiv (N : ℕ) : { p : PoincareRow N // 0 < p.1.1 } ≃ { p : PoincareRow N // 0 < p.1.1 } where
  toFun p := ⟨⟨(p.1.1.1, p.1.1.2 + (p.1.1.1 : ℤ)), Or.inr <| by have hp := p.1.2.resolve_left fun h0 ↦ p.2.ne' h0.1; exact ⟨hp.1, hp.2.1, isCoprime_comm.mp (by simpa using (IsCoprime.add_mul_left_left_iff (x := p.1.1.2) (y := (p.1.1.1 : ℤ)) (z := 1)).mpr hp.2.2.symm)⟩⟩, p.2⟩
  invFun p := ⟨⟨(p.1.1.1, p.1.1.2 - (p.1.1.1 : ℤ)), Or.inr <| by have hp := p.1.2.resolve_left fun h0 ↦ p.2.ne' h0.1; exact ⟨hp.1, hp.2.1, isCoprime_comm.mp (by simpa [sub_eq_add_neg] using (IsCoprime.add_mul_left_left_iff (x := p.1.1.2) (y := (p.1.1.1 : ℤ)) (z := -1)).mpr hp.2.2.symm)⟩⟩, p.2⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
private lemma cexp_poincareMatrix_smul {N : ℕ} (p : PoincareRow N) (hp : 0 < p.1.1) (n : ℕ) (u : (ZMod p.1.1)ˣ) (hu : (u : ZMod p.1.1) = (p.1.2 : ZMod p.1.1)) (τ : UpperHalfPlane) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℂ) / (p.1.1 : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / ((p.1.1 : ℂ) * ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)))) := by
  have : NeZero p.1.1 := ⟨hp.ne'⟩; have hcop : IsCoprime (p.1.1 : ℤ) p.1.2 := (p.2.resolve_left fun h0 ↦ hp.ne' h0.1).2.2
  have hu' : unitOfIntCoprime p.1.2 hcop = u := by ext1; exact hu.symm
  have hz : (Int.gcdA p.1.2 (p.1.1 : ℤ) : ZMod p.1.1) = ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ZMod p.1.1) := by rw [← hu', ZMod.natCast_zmod_val]; rfl
  obtain ⟨j, hj⟩ : (p.1.1 : ℤ) ∣ Int.gcdA p.1.2 (p.1.1 : ℤ) - ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℤ) := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have hdiff : (Int.gcdA p.1.2 (p.1.1 : ℤ) : ℂ) / (p.1.1 : ℂ) = ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℂ) / (p.1.1 : ℂ) + (j : ℂ) := by
    have hjC : (Int.gcdA p.1.2 (p.1.1 : ℤ) : ℂ) - ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℂ) = (p.1.1 : ℂ) * (j : ℂ) := by exact_mod_cast hj
    field_simp [Nat.cast_ne_zero.mpr hp.ne']; linear_combination hjC
  rw [poincareMatrix_smul_eq p hp, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, hdiff,
    show 2 * Real.pi * Complex.I * (n : ℂ) * (((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℂ) / (p.1.1 : ℂ) + (j : ℂ)) =
      ((n * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (n : ℂ) * ((u⁻¹ : (ZMod p.1.1)ˣ).1.val : ℂ) / (p.1.1 : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]; congr 2; ring
private lemma poincareTerm_add_one {k N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (p : { p : PoincareRow N // 0 < p.1.1 }) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poincareTerm k N (⇑χ) n p.1 ⟨((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ = poincareTerm k N (⇑χ) n (poincareRowShiftEquiv N p).1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ := by
  let p' := poincareRowShiftEquiv N p; have hp1 := p.1.2.resolve_left fun h0 ↦ p.2.ne' h0.1
  have hχ : (p.1.1.2 : ZMod N) = (p'.1.1.2 : ZMod N) := by simp only [p', poincareRowShiftEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_natCast]; rw [(ZMod.natCast_eq_zero_iff p.1.1.1 N).mpr hp1.2.1, add_zero]
  have hden : (p.1.1.1 : ℂ) * (((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (p.1.1.2 : ℂ) = (p'.1.1.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (p'.1.1.2 : ℂ) := by
    simp only [p', poincareRowShiftEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_natCast, Complex.ofReal_add, Complex.ofReal_one]; ring
  let u := unitOfIntCoprime p.1.1.2 hp1.2.2; let u' : (ZMod p'.1.1.1)ˣ := u
  have hu' : (u' : ZMod p'.1.1.1) = (p'.1.1.2 : ZMod p'.1.1.1) := by change (u : ZMod p.1.1.1) = (((p.1.1.2 + (p.1.1.1 : ℤ)) : ℤ) : ZMod p.1.1.1); simp [u, unitOfIntCoprime, ZMod.natCast_self]
  simp only [poincareTerm]; rw [cexp_poincareMatrix_smul p.1 p.2 n u rfl, cexp_poincareMatrix_smul p'.1 p'.2 n u' hu', hχ, hden]; rfl
private lemma poincareFiber_fst_eq {N : ℕ} (hN : 1 ≤ N) {a : ℕ} (p : { p : { p : PoincareRow N // 0 < p.1.1 } // p.1.1.1 / N - 1 = a }) : p.1.1.1.1 = N * (a + 1) := by
  have hp := p.1.1.2.resolve_left fun h0 ↦ p.1.2.ne' h0.1; have hdiv : 1 ≤ p.1.1.1.1 / N := Nat.div_pos (Nat.le_of_dvd p.1.2 hp.2.1) hN
  rw [← Nat.mul_div_cancel' hp.2.1, show p.1.1.1.1 / N = a + 1 by have := p.2; omega]
private def poincareFiberEquiv {N : ℕ} (hN : 1 ≤ N) (a : ℕ) : (ZMod (N * (a + 1)))ˣ × ℤ ≃ { p : { p : PoincareRow N // 0 < p.1.1 } // p.1.1.1 / N - 1 = a } where
  toFun xq :=
    let c := N * (a + 1); have hc_pos : 0 < c := by positivity
    have : NeZero c := ⟨hc_pos.ne'⟩; have hcop0 : IsCoprime (xq.1.1.val : ℤ) (c : ℤ) := by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime xq.1))
    ⟨⟨⟨(c, (xq.1.1.val : ℤ) + (c : ℤ) * xq.2), Or.inr ⟨hc_pos, dvd_mul_right N _, isCoprime_comm.mp ((IsCoprime.add_mul_left_left_iff (x := (xq.1.1.val : ℤ)) (y := (c : ℤ)) (z := xq.2)).mpr hcop0)⟩⟩, hc_pos⟩, by simp [c, Nat.mul_div_right _ hN]⟩
  invFun p := (unitOfIntCoprime p.1.1.1.2 (poincareFiber_fst_eq hN p ▸ (p.1.1.2.resolve_left fun h0 ↦ p.1.2.ne' h0.1).2.2), p.1.1.1.2 / ((N * (a + 1) : ℕ) : ℤ))
  left_inv xq := by
    rcases xq with ⟨x, q⟩; have : NeZero (N * (a + 1)) := ⟨by positivity⟩
    ext1; · ext1; dsimp only [unitOfIntCoprime]; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · dsimp only; rw [add_comm, Int.mul_add_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt x.1)), add_zero]
  right_inv p := by have : NeZero (N * (a + 1)) := ⟨by positivity⟩; ext1; ext1; ext1; ext1; exact (poincareFiber_fst_eq hN p).symm; dsimp only [unitOfIntCoprime]; rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
private lemma tsum_integral_shift_eq_besselIntegral {k : ℕ} (hk3 : 3 ≤ k) (m : ℤ) {β y : ℝ} (hβ : 0 ≤ β) (hy : 0 < y) (r : ℝ) :
    ∑' q : ℤ, ∫ t in (0 : ℝ)..1, (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I))) = besselIntegral k (m : ℝ) β := by
  let h : ℝ → ℂ := fun w ↦ ((w : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * ((w : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / ((w : ℂ) + (y : ℂ) * Complex.I)))
  have hw_ne : ∀ w : ℝ, (w : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun w hw ↦ hy.ne' (by simpa using congr_arg Complex.im hw)
  have hcont : Continuous h := (Continuous.zpow₀ (by fun_prop) _ fun w ↦ Or.inl (hw_ne w)).mul
    (Complex.continuous_exp.comp (continuous_const.mul ((by fun_prop : Continuous fun w : ℝ ↦ (m : ℂ) * ((w : ℂ) + (y : ℂ) * Complex.I)).add (continuous_const.div (by fun_prop) hw_ne))))
  have hint : Integrable h := ((integrable_inv_sq_add_one_pow (by omega : 2 ≤ k)).comp_div hy.ne').const_mul
    (Real.exp (2 * Real.pi * (m : ℝ) * y) * y ^ (-(k : ℤ))) |>.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      have hns : ‖(w : ℂ) + (y : ℂ) * Complex.I‖ = y * Real.sqrt ((w / y) ^ 2 + 1) := by
        rw [← Real.sqrt_sq (norm_nonneg ((w : ℂ) + (y : ℂ) * Complex.I)), ← Complex.normSq_eq_norm_sq,
          show Complex.normSq ((w : ℂ) + (y : ℂ) * Complex.I) = y ^ 2 * ((w / y) ^ 2 + 1) by simp [Complex.normSq_apply]; field_simp [hy.ne'], Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
      have hnorm_zpow : ‖((w : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ = y ^ (-(k : ℤ)) * ((w / y) ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
        rw [norm_zpow, hns, mul_zpow, ← Real.rpow_intCast (Real.sqrt _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
      have hnorm_exp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * ((w : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / ((w : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ Real.exp (2 * Real.pi * (m : ℝ) * y) := by
        rw [Complex.norm_exp, Real.exp_le_exp, show (-2 * Real.pi * Complex.I * ((m : ℂ) * ((w : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / ((w : ℂ) + (y : ℂ) * Complex.I))).re =
          2 * Real.pi * ((m : ℂ) * ((w : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / ((w : ℂ) + (y : ℂ) * Complex.I)).im by simp [Complex.mul_re], Complex.add_im, Complex.div_im]; simp [Complex.normSq_apply]
        have : 0 ≤ β * y / (w * w + y * y) := div_nonneg (mul_nonneg hβ hy.le) (add_nonneg (mul_self_nonneg w) (mul_self_nonneg y))
        nlinarith [Real.pi_pos, show 2 * Real.pi * ((m : ℝ) * y + -(β * y) / (w * w + y * y)) = 2 * Real.pi * (m : ℝ) * y - 2 * Real.pi * (β * y / (w * w + y * y)) by ring]
      rw [norm_mul, hnorm_zpow]; exact (mul_le_mul_of_nonneg_left hnorm_exp (by positivity)).trans_eq (by ring))
  have huniv : (⋃ q : ℤ, Set.Ioc (r + (q : ℝ)) (r + (q : ℝ) + 1)) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]; exact ⟨⌈w - r⌉ - 1, by push_cast; constructor <;> linarith [Int.ceil_lt_add_one (w - r), Int.le_ceil (w - r)]⟩
  have hdisj : Pairwise (fun q₁ q₂ : ℤ ↦ Disjoint (Set.Ioc (r + (q₁ : ℝ)) (r + (q₁ : ℝ) + 1)) (Set.Ioc (r + (q₂ : ℝ)) (r + (q₂ : ℝ) + 1))) := fun q₁ q₂ hne ↦ by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hlt
    · rw [Set.disjoint_left]; intro w h₁ h₂; linarith [h₁.2, h₂.1, (by exact_mod_cast Int.add_one_le_of_lt hlt : (q₁ : ℝ) + 1 ≤ q₂)]
    · exact absurd rfl hne
    · rw [Set.disjoint_left]; intro w h₁ h₂; linarith [h₂.2, h₁.1, (by exact_mod_cast Int.add_one_le_of_lt hlt : (q₂ : ℝ) + 1 ≤ q₁)]
  have htsum := integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (by rw [huniv]; exact hint.integrableOn); rw [huniv, setIntegral_univ] at htsum
  have hterm : ∀ q : ℤ, ∫ t in (0 : ℝ)..1, h (t + r + (q : ℝ)) = ∫ w in Set.Ioc (r + (q : ℝ)) (r + (q : ℝ) + 1), h w := fun q ↦ by
    rw [show (fun t : ℝ ↦ h (t + r + (q : ℝ))) = fun t ↦ h (t + (r + q)) by ext; ring_nf, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1, intervalIntegral.integral_of_le (by linarith)]
  simp_rw [← hterm] at htsum; exact htsum.symm.trans (besselIntegralAt_eq_besselIntegral hk3 (m : ℝ) hβ hy)
private lemma summable_succ_pow_mul_exp (p : ℕ) {ε : ℝ} (hε : 0 < ε) : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ε)) := by
  let q : ℝ := Real.exp (-2 * Real.pi * ε); have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : ‖q‖ < 1 := by simpa [q, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using hq_lt
  refine ((summable_pow_mul_geometric_of_norm_lt_one p hq).comp_injective Nat.succ_injective).congr fun m ↦ ?_
  dsimp [Function.comp_def, q]; rw [show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * ε) by ring, Real.exp_natCast_mul]
private lemma poincare_kloosterman_integrand {k N : ℕ} [NeZero N] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N) (n a : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y)
    (x : (ZMod (N * (a + 1)))ˣ) (q : ℤ) (t : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * poincareTerm k N (⇑χ) n (poincareFiberEquiv hN a (x, q)).1.1 ⟨(t : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩ =
    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) * (((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) *
      (χ ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ZMod N) * Complex.exp (2 * Real.pi * Complex.I * (((m * ((x : (ZMod (N * (a + 1)))ˣ).1.val : ℤ) +
        (n : ℤ) * ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ℤ)) : ℤ) : ℂ) / ((N * (a + 1) : ℕ) : ℂ))))) *
      ((((t + (x.1.val : ℝ) / ((N * (a + 1) : ℕ) : ℝ) + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (((t + (x.1.val : ℝ) / ((N * (a + 1) : ℕ) : ℝ) + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) +
          (((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) / (((t + (x.1.val : ℝ) / ((N * (a + 1) : ℕ) : ℝ) + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) := by
  let c := N * (a + 1); have hc_pos : 0 < c := by positivity
  have : NeZero c := ⟨hc_pos.ne'⟩; let d₀ := x.1.val; let r : ℝ := (d₀ : ℝ) / (c : ℝ); let p := (poincareFiberEquiv hN a (x, q)).1
  have hcop_mul : IsCoprime ((N : ℤ) * ((a + 1 : ℕ) : ℤ)) (d₀ : ℤ) := by change IsCoprime ((N * (a + 1) : ℕ) : ℤ) (x.1.val : ℤ); exact (Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime x)).symm.intCast
  let v : (ZMod N)ˣ := unitOfIntCoprime (d₀ : ℤ) hcop_mul.of_mul_left_left
  have hv_inv : ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod N) := by
    have hdvd_c : (c : ℤ) ∣ (((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) * (d₀ : ℤ) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one, show ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod c) * (d₀ : ZMod c) = 1 by simp [d₀], sub_self]
    have hmul_N : ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod N) * (v : ZMod N) = 1 := by simpa [v, unitOfIntCoprime, sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (dvd_trans (by exact_mod_cast dvd_mul_right N (a + 1)) hdvd_c)
    calc ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod N) * (v : ZMod N) * ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hmul_N, one_mul]
      _ = ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod N) := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hχ_eq : starRingEnd ℂ (χ (p.1.1.2 : ZMod N)) = χ ((x⁻¹ : (ZMod c)ˣ).1.val : ZMod N) := by
    have hcast : (p.1.1.2 : ZMod N) = (v : ZMod N) := by simp only [p, poincareFiberEquiv, Equiv.coe_fn_mk, v, unitOfIntCoprime, d₀, Int.cast_add, Int.cast_mul, Int.cast_natCast]; rw [(ZMod.natCast_eq_zero_iff c N).mpr (dvd_mul_right N _), zero_mul, add_zero]
    rw [hcast, star_dirichletChar_unit, hv_inv]
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'; have hw_ne : ((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ hy.ne' (by simpa using congr_arg Complex.im h)
  have hlin : (p.1.1.1 : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) + (p.1.1.2 : ℂ) = (c : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    change (c : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) + ((d₀ : ℤ) + (c : ℤ) * q : ℤ) = _; simp only [r, d₀]; push_cast; field_simp [hcC]; ring
  let x' : (ZMod p.1.1.1)ˣ := x; have hux : (x' : ZMod p.1.1.1) = (p.1.1.2 : ZMod p.1.1.1) := by change (x : ZMod c) = (((d₀ : ℤ) + (c : ℤ) * q : ℤ) : ZMod c); simp [d₀, ZMod.natCast_self]
  have hexp_t : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : (ZMod c)ˣ).1.val : ℂ) / (c : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [show -2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) = ((m * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I) +
        2 * Real.pi * Complex.I * (m : ℂ) * ((x : (ZMod c)ˣ).1.val : ℂ) / (c : ℂ) + -2 * Real.pi * Complex.I * (m : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) by simp only [r, d₀]; push_cast; field_simp [hcC]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add, Complex.exp_add]
  simp only [poincareTerm]
  rw [cexp_poincareMatrix_smul p.1 p.2 n x' hux, hχ_eq, hlin, mul_zpow, hexp_t, show (p.1.1.1 : ℂ) = (c : ℂ) from rfl, show ((x'⁻¹ : (ZMod p.1.1.1)ˣ).1.val : ℂ) = ((x⁻¹ : (ZMod c)ˣ).1.val : ℂ) from rfl,
    show Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / ((c : ℂ) * ((c : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) = Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) by congr 1; push_cast; field_simp [hcC, hw_ne],
    show Complex.exp (2 * Real.pi * Complex.I * (((m * ((x : (ZMod c)ˣ).1.val : ℤ) + (n : ℤ) * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : (ZMod c)ˣ).1.val : ℂ) / (c : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x⁻¹ : (ZMod c)ˣ).1.val : ℂ) / (c : ℂ)) by rw [← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (((n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I))) = Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) * Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (((t + r + (q : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) by rw [← Complex.exp_add]; congr 1; ring]
  dsimp only [r, d₀, c]; ring
private lemma kloosterman_zmod_inv_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (m : ℤ) (n a : ℕ) :
    (∑ x : (ZMod (N * (a + 1)))ˣ, χ ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ZMod N) * Complex.exp (2 * Real.pi * Complex.I *
      (((m * ((x : (ZMod (N * (a + 1)))ˣ).1.val : ℤ) + (n : ℤ) * ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ℤ)) : ℤ) : ℂ) / ((N * (a + 1) : ℕ) : ℂ))) = kloostermanSum N (⇑χ) m (n : ℤ) (N * (a + 1)) := by
  have hc_pos : 0 < N * (a + 1) := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [Fintype.sum_equiv (Equiv.inv (ZMod (N * (a + 1)))ˣ) _ (fun u ↦ χ ((u : (ZMod (N * (a + 1)))ˣ).1.val : ZMod N) * Complex.exp (2 * Real.pi * Complex.I *
    (((m * ((u⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ℤ) + (n : ℤ) * ((u : (ZMod (N * (a + 1)))ˣ).1.val : ℤ)) : ℤ) : ℂ) / ((N * (a + 1) : ℕ) : ℂ))) fun u ↦ by simp]
  unfold kloostermanSum; split_ifs with hc0 hc1
  · exact absurd hc0 hc_pos.ne'
  · have hN1 := Nat.eq_one_of_mul_eq_one_right hc1; have ha0 : a = 0 := by have := Nat.eq_one_of_mul_eq_one_left hc1; omega
    subst hN1 ha0; have hu1 : ∀ u : (ZMod (1 * (0 + 1)))ˣ, u = 1 := fun u ↦ Units.ext (Subsingleton.elim (α := ZMod 1) _ _)
    rw [Finset.sum_eq_single 1 (fun u _ hne ↦ absurd (hu1 u) hne) (fun h ↦ absurd (Finset.mem_univ 1) h)]
    have h10 : ∀ u : ZMod (1 * (0 + 1)), ZMod.val u = 0 := fun u ↦ Nat.lt_one_iff.mp (ZMod.val_lt u)
    simp only [h10, Nat.cast_zero, mul_zero, add_zero, Int.cast_zero, zero_div, Complex.exp_zero, mul_one]; exact congrArg χ (Subsingleton.elim _ _)
  · exact Finset.sum_congr rfl fun u _ ↦ by congr 2
private lemma tsum_fiber_split {N : ℕ} (hN : 1 ≤ N) (F : { p : PoincareRow N // 0 < p.1.1 } → ℂ) (hF : Summable F) :
    (∀ a : ℕ, Summable fun xq : (ZMod (N * (a + 1)))ˣ × ℤ ↦ F (poincareFiberEquiv hN a xq).1) ∧
      (∑' p, F p) = ∑' a : ℕ, ∑' xq : (ZMod (N * (a + 1)))ˣ × ℤ, F (poincareFiberEquiv hN a xq).1 := by
  have hfib : Summable (fun s : Σ a : ℕ, { p : { p : PoincareRow N // 0 < p.1.1 } // p.1.1.1 / N - 1 = a } ↦
      F (Equiv.sigmaFiberEquiv (fun p : { p : PoincareRow N // 0 < p.1.1 } ↦ p.1.1.1 / N - 1) s)) :=
    (Equiv.summable_iff (Equiv.sigmaFiberEquiv fun p : { p : PoincareRow N // 0 < p.1.1 } ↦ p.1.1.1 / N - 1)).mpr hF
  refine ⟨fun a ↦ hF.comp_injective (Subtype.val_injective.comp (poincareFiberEquiv hN a).injective), ?_⟩
  rw [← (Equiv.sigmaFiberEquiv (fun p : { p : PoincareRow N // 0 < p.1.1 } ↦ p.1.1.1 / N - 1)).tsum_eq,
    hfib.tsum_sigma' fun _ ↦ hF.comp_injective Subtype.val_injective]
  exact tsum_congr fun a ↦ ((poincareFiberEquiv hN a).tsum_eq fun p ↦ F p.1).symm
private lemma fourierCoeff_poincareTail {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y)
    (hterm_cont : ∀ p : { p : PoincareRow N // 0 < p.1.1 }, Continuous fun x : ℝ ↦ poincareTerm k N (⇑χ) n p.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩)
    (G : C(AddCircle (1 : ℝ), ℂ)) (hG : ∀ x : ℝ, G (x : AddCircle (1 : ℝ)) = ∑' p : { p : PoincareRow N // 0 < p.1.1 }, poincareTerm k N (⇑χ) n p.1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩) (m : ℤ) :
    fourierCoeff G m = if 0 < m then Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) *
      ∑' a : ℕ, ((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ) m (n : ℤ) (N * (a + 1)) * besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2) else 0 := by
  have : NeZero N := ⟨by omega⟩; let τx : ℝ → UpperHalfPlane := fun x ↦ ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
  have hτ0 : τx 0 = ⟨(y : ℂ) * Complex.I, by simp [hy]⟩ := UpperHalfPlane.ext (by simp [τx])
  rw [fourierCoeff_eq_intervalIntegral G m 0, one_div_one, one_smul, zero_add, intervalIntegral.integral_of_le zero_le_one]
  have hf_eq : ∀ x : ℝ, fourier (-m) (x : AddCircle (1 : ℝ)) • G (x : AddCircle (1 : ℝ)) =
      ∑' p : { p : PoincareRow N // 0 < p.1.1 }, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * poincareTerm k N (⇑χ) n p.1 (τx x) := fun x ↦ by
    rw [smul_eq_mul, fourier_coe_apply, hG x, show 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) by push_cast; ring]
    exact (((summable_norm_poincareTerm hk3 hN χ hn (τx x)).subtype _).of_norm.hasSum.mul_left _).tsum_eq.symm
  simp_rw [hf_eq]; obtain ⟨C₁, _, hC₁⟩ := poincareTerm_norm_le_on (k := k) χ n hy (by norm_num : (0 : ℝ) ≤ 1)
  have hint_p : ∀ p : { p : PoincareRow N // 0 < p.1.1 }, IntegrableOn (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * poincareTerm k N (⇑χ) n p.1 (τx x)) (Set.Ioc 0 1) :=
    fun p ↦ ((Complex.continuous_exp.comp (by fun_prop)).mul (hterm_cont p)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_int : Summable (fun p : { p : PoincareRow N // 0 < p.1.1 } ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * poincareTerm k N (⇑χ) n p.1 (τx x)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ by
      calc ∫ x in Set.Ioc (0 : ℝ) 1, ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * poincareTerm k N (⇑χ) n p.1 (τx x)‖
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, C₁ * ‖poincareTerm k N (⇑χ) n p.1 (τx 0)‖ := setIntegral_mono_on (hint_p p).norm (integrableOn_const (hs := by simp)) measurableSet_Ioc fun x hx ↦ by
            rw [norm_mul, (by rw [Complex.norm_exp]; simp [Complex.mul_re] : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1), one_mul, hτ0]
            exact hC₁ p x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        _ = C₁ * ‖poincareTerm k N (⇑χ) n p.1 (τx 0)‖ := by simp [Measure.real, Set.univ_inter]) (((summable_norm_poincareTerm hk3 hN χ hn (τx 0)).subtype _).mul_left C₁)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_p hsum_int]
  have hsum_I : Summable (fun p : { p : PoincareRow N // 0 < p.1.1 } ↦ ∫ x in Set.Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * poincareTerm k N (⇑χ) n p.1 (τx x)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ MeasureTheory.norm_integral_le_integral_norm _) hsum_int).of_norm
  obtain ⟨hsum_a, hsplit_fib⟩ := tsum_fiber_split hN _ hsum_I
  have ha_term : ∀ a : ℕ, (∑' xq : (ZMod (N * (a + 1)))ˣ × ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * poincareTerm k N (⇑χ) n (poincareFiberEquiv hN a xq).1.1 (τx t)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) * (((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) *
        kloostermanSum N (⇑χ) m (n : ℤ) (N * (a + 1)) * besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)) := fun a ↦ by
    rw [(hsum_a a).tsum_prod' (fun x ↦ (hsum_a a).comp_injective fun _ _ h ↦ (Prod.mk.inj h).2), tsum_fintype]
    have hx_term : ∀ x : (ZMod (N * (a + 1)))ˣ, (∑' q : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * poincareTerm k N (⇑χ) n (poincareFiberEquiv hN a (x, q)).1.1 (τx t)) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) * (((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) *
          (χ ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ZMod N) * Complex.exp (2 * Real.pi * Complex.I * (((m * ((x : (ZMod (N * (a + 1)))ˣ).1.val : ℤ) +
            (n : ℤ) * ((x⁻¹ : (ZMod (N * (a + 1)))ˣ).1.val : ℤ)) : ℤ) : ℂ) / ((N * (a + 1) : ℕ) : ℂ))) * besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)) := fun x ↦ by
      rw [tsum_congr fun q ↦ by rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_congr fun t _ ↦ poincare_kloosterman_integrand hN χ n a m hy x q t, intervalIntegral.integral_const_mul],
        tsum_mul_left, tsum_integral_shift_eq_besselIntegral hk3 m (by positivity) hy ((x.1.val : ℝ) / ((N * (a + 1) : ℕ) : ℝ)), mul_assoc]
    rw [Finset.sum_congr rfl fun x _ ↦ hx_term x, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, kloosterman_zmod_inv_eq χ m n a]
  rw [hsplit_fib, tsum_congr ha_term]; by_cases hm : 0 < m
  · rw [ite_eq_left hm, tsum_mul_left]
  · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hm
    rw [ite_eq_right hm, tsum_congr fun a ↦ by rw [besselIntegral_eq_zero_of_nonpos hk3 hm0 (by positivity), mul_zero, mul_zero], tsum_zero]

/-- Exact Fourier expansion of the weight-`k` level-`N` Poincaré series `P_{n, N, χ}(τ)`. -/
theorem poincareSeries_eq_tsum_fourier {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) (τ : UpperHalfPlane) :
    poincareSeries k N (⇑χ) n τ = ∑' m : ℕ, poincareFourierCoeff k N (⇑χ) n (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)) := by
  have : NeZero N := ⟨by omega⟩; let p₀ : PoincareRow N := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
  have hsplit : poincareSeries k N (⇑χ) n τ = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) + ∑' p : { p : PoincareRow N // 0 < p.1.1 }, poincareTerm k N (⇑χ) n p.1 τ := by
    rw [poincareSeries, ← ((summable_norm_poincareTerm hk3 hN χ hn τ).of_norm).tsum_subtype_add_tsum_subtype_compl {p₀}]
    have h0 : ∀ p : PoincareRow N, p = p₀ ↔ p.1.1 = 0 := fun p ↦ ⟨fun h ↦ by simp [h, p₀], fun h ↦ by rcases p.2 with ⟨_, hd⟩ | ⟨hc, _⟩; exacts [Subtype.ext (Prod.ext h hd), by omega]⟩
    let e : (({p₀} : Set (PoincareRow N))ᶜ : Set (PoincareRow N)) ≃ { p : PoincareRow N // 0 < p.1.1 } :=
      ⟨fun p ↦ ⟨p.1, Nat.pos_of_ne_zero fun h0' ↦ p.2 ((h0 p.1).mpr h0')⟩, fun p ↦ ⟨p.1, fun h ↦ p.2.ne' ((h0 p.1).mp h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [tsum_singleton p₀ (fun p ↦ poincareTerm k N (⇑χ) n p τ), show poincareTerm k N (⇑χ) n p₀ τ = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) by simp [poincareTerm, p₀, poincareMatrix]]
    exact congrArg (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) + ·) (e.tsum_eq fun p ↦ poincareTerm k N (⇑χ) n p.1 τ)
  let y : ℝ := τ.im; have hy : 0 < y := τ.im_pos; let τx : ℝ → UpperHalfPlane := fun x ↦ ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩
  let g : ℝ → ℂ := fun x ↦ ∑' p : { p : PoincareRow N // 0 < p.1.1 }, poincareTerm k N (⇑χ) n p.1 (τx x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp [g]; conv_rhs => rw [← (poincareRowShiftEquiv N).tsum_eq]
    exact tsum_congr fun p ↦ by convert poincareTerm_add_one χ n p hy x
  have hterm_cont : ∀ p : { p : PoincareRow N // 0 < p.1.1 }, Continuous (fun x : ℝ ↦ poincareTerm k N (⇑χ) n p.1 (τx x)) := fun p ↦ by
    have hden_ne : ∀ x : ℝ, (p.1.1.1 : ℂ) * (τx x : ℂ) + (p.1.1.2 : ℂ) ≠ 0 := fun x ↦ linear_pos_ne_zero p.2 p.1.1.2 (τx x)
    have hsmul_cont : Continuous (fun x : ℝ ↦ ((poincareMatrix p.1 • τx x : UpperHalfPlane) : ℂ)) := by
      simp_rw [poincareMatrix_smul_eq p.1 p.2]; exact continuous_const.sub (continuous_const.div (continuous_const.mul ((continuous_const.mul (by fun_prop)).add continuous_const)) fun x ↦ mul_ne_zero (Nat.cast_ne_zero.mpr p.2.ne') (hden_ne x))
    exact (Continuous.mul continuous_const (Continuous.zpow₀ ((continuous_const.mul (by fun_prop)).add continuous_const) _ fun x ↦ Or.inl (hden_ne x))).mul (Complex.continuous_exp.comp (continuous_const.mul hsmul_cont))
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    obtain ⟨C, _, hC⟩ := poincareTerm_norm_le_on (k := k) χ n hy (by positivity : 0 ≤ |x₀| + 1)
    have hτ0 : τx 0 = ⟨(y : ℂ) * Complex.I, by simp [hy]⟩ := UpperHalfPlane.ext (by simp [τx])
    exact (continuousOn_tsum (fun p ↦ (hterm_cont p).continuousOn) (((summable_norm_poincareTerm hk3 hN χ hn (τx 0)).subtype _).mul_left C)
      fun p x hx ↦ by dsimp only [Function.comp_def]; rw [hτ0]; exact hC p x (abs_le.mpr hx)).continuousAt (Icc_mem_nhds (a := -(|x₀| + 1)) (b := |x₀| + 1) (by linarith [neg_abs_le x₀]) (by linarith [le_abs_self x₀]))
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨hg_per.lift, continuous_coinduced_dom.mpr hg_cont⟩
  have hcoeff := fun m ↦ fourierCoeff_poincareTail hk3 hN χ hn hy hterm_cont G (fun x ↦ hg_per.lift_coe x) m
  have hsum_G : Summable (fourierCoeff G) := by
    obtain ⟨C, _, hC⟩ := norm_poincareFourierCoeff_le hk3 hN χ hn
    have hpos_sum : Summable (fun m : ℕ ↦ fourierCoeff G ((m + 1 : ℕ) : ℤ)) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [hcoeff _]
        simp only [show (0 : ℤ) < ((m + 1 : ℕ) : ℤ) by positivity, ↓reduceIte, norm_mul,
          show (((m + 1 : ℕ) : ℤ) : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I_mul, show ((y : ℂ) * Complex.I).im = y by simp,
          Int.cast_natCast]
        rw [show (∑' a : ℕ, ((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ) ((m + 1 : ℕ) : ℤ) (n : ℤ) (N * (a + 1)) * besselIntegral k ((m + 1 : ℕ) : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)) =
            poincareFourierCoeff k N (⇑χ) n (m + 1) - (if m + 1 = n then (1 : ℂ) else 0) by rw [poincareFourierCoeff]; push_cast; ring]
        have hbd1 : ‖poincareFourierCoeff k N (⇑χ) n (m + 1) - (if m + 1 = n then (1 : ℂ) else 0)‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (k - 1) + 1 := (norm_sub_le _ _).trans (add_le_add (hC (m + 1) (by omega)) (by split_ifs <;> simp))
        calc Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) * ‖poincareFourierCoeff k N (⇑χ) n (m + 1) - (if m + 1 = n then (1 : ℂ) else 0)‖
            ≤ Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) * (C * ((m + 1 : ℕ) : ℝ) ^ (k - 1) + 1) := by gcongr
          _ = C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) + ((m + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) := by simp; ring)
        (((summable_succ_pow_mul_exp (k - 1) hy).mul_left C).add (summable_succ_pow_mul_exp 0 hy))).of_norm
    obtain ⟨s, hs⟩ := hpos_sum; exact ((TauCeti.hasSum_int_iff_natCast_sub (k := (-1 : ℤ)) (f := fourierCoeff G) fun j hj ↦ by simp [hcoeff j, show ¬ (0 : ℤ) < j by omega]).mpr (by simpa [sub_neg_eq_add, add_comm] using hs)).summable
  have hpos_G : HasSum (fun m : ℕ ↦ (∑' a : ℕ, ((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ) ((m + 1 : ℕ) : ℤ) (n : ℤ) (N * (a + 1)) *
      besselIntegral k ((m + 1 : ℕ) : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) (g τ.re) := by
    have hiff := (TauCeti.hasSum_int_iff_natCast_sub (k := (-1 : ℤ)) (f := fun m : ℤ ↦ fourierCoeff G m • fourier m (τ.re : AddCircle (1 : ℝ)))
      fun j hj ↦ by simp [hcoeff j, show ¬ (0 : ℤ) < j by omega]).mp (has_pointwise_sum_fourier_series_of_summable hsum_G (τ.re : AddCircle (1 : ℝ)))
    rw [show G (τ.re : AddCircle (1 : ℝ)) = g τ.re from hg_per.lift_coe τ.re] at hiff
    refine hiff.congr_fun fun m ↦ ?_
    rw [show ((m : ℤ) - (-1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by omega, smul_eq_mul, hcoeff ((m + 1 : ℕ) : ℤ), ite_eq_left (by positivity : (0 : ℤ) < ((m + 1 : ℕ) : ℤ)), fourier_coe_apply]
    have hexp_τ : Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * ((y : ℂ) * Complex.I)) * Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (τ.re : ℂ) / ((1 : ℝ) : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.re_add_im τ]; push_cast; simp only [y, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]; ring_nf
    conv_rhs => rw [mul_right_comm, hexp_τ]
    push_cast; exact mul_comm _ _
  have h1_sum : HasSum (fun m : ℕ ↦ (if m + 1 = n then (1 : ℂ) else 0) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))) (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) := by
    convert hasSum_ite_eq (n - 1) (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) using 1
    ext m; by_cases hm : m = n - 1; · simp [hm, (by omega : n - 1 + 1 = n)]
    · simp [hm, show m + 1 ≠ n by omega]
  have hg_eq : ∑' p : { p : PoincareRow N // 0 < p.1.1 }, poincareTerm k N (⇑χ) n p.1 τ = g τ.re := by dsimp [g]; simp_rw [show τx τ.re = τ by ext; exact Complex.re_add_im (τ : ℂ)]
  rw [hsplit, hg_eq, ← hpos_G.tsum_eq, ← h1_sum.tsum_eq, ← h1_sum.summable.tsum_add hpos_G.summable]; exact tsum_congr fun m ↦ by simp only [poincareFourierCoeff, add_mul, Nat.cast_add, Nat.cast_one]

/-- Holomorphy of `poincareSeries k N χ n` on the upper half-plane `{τ : ℂ | 0 < τ.im}`. -/
theorem differentiableOn_poincareSeries {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ if h : 0 < τ.im then poincareSeries k N (⇑χ) n ⟨τ, h⟩ else 0) { τ : ℂ | 0 < τ.im } := by
  let f : ℕ → ℂ → ℂ := fun m τ ↦ poincareFourierCoeff k N (⇑χ) n (m + 1) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)
  let f' : ℕ → ℂ → ℂ →L[ℂ] ℂ := fun m τ ↦ ContinuousLinearMap.toSpanSingleton ℂ (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * f m τ)
  have hdiff : DifferentiableOn ℂ (fun τ : ℂ ↦ ∑' m : ℕ, f m τ) { τ : ℂ | 0 < τ.im } := by
    obtain ⟨C, _, hbd⟩ := norm_poincareFourierCoeff_le hk3 hN χ hn
    refine differentiableOn_tsum_of_local_ball_bound (f := f) (f' := f') fun τ₀ hτ₀ ↦ ?_; have hε : 0 < τ₀.im / 2 := half_pos hτ₀
    have hexp_bd : ∀ (m : ℕ) {τ : ℂ}, τ ∈ Metric.ball τ₀ (τ₀.im / 2) → ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖ ≤ Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) := fun m τ hτ ↦ by
      have him : τ₀.im / 2 ≤ τ.im := by linarith [(abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ))).1, show (τ - τ₀).im = τ.im - τ₀.im from by simp]
      rw [norm_cexp_two_pi_I_mul, Real.exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ))]
    refine ⟨τ₀.im / 2, hε, fun m ↦ C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))),
      fun m ↦ (2 * Real.pi * C) * (((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))),
      (summable_succ_pow_mul_exp (k - 1) hε).mul_left C, (summable_succ_pow_mul_exp k hε).mul_left (2 * Real.pi * C), ?_, ?_, ?_⟩
    · intro m τ _; exact (((Complex.hasDerivAt_exp _).comp τ (by simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ)))).const_mul (poincareFourierCoeff k N (⇑χ) n (m + 1)) |>.congr_deriv (by dsimp [f]; ring)).hasFDerivAt
    · intro m τ hτ; rw [show ‖f m τ‖ = ‖poincareFourierCoeff k N (⇑χ) n (m + 1)‖ * ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖ from norm_mul _ _]
      exact (mul_le_mul (hbd (m + 1) (by omega)) (hexp_bd m hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · intro m τ hτ
      have hnf' : ‖f' m τ‖ = (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) * (‖poincareFourierCoeff k N (⇑χ) n (m + 1)‖ * ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖) := by simp only [f', ContinuousLinearMap.norm_toSpanSingleton, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast, f]
      rw [hnf']
      calc (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) * (‖poincareFourierCoeff k N (⇑χ) n (m + 1)‖ * ‖Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)‖)
          ≤ (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) * ((C * ((m + 1 : ℕ) : ℝ) ^ (k - 1)) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by gcongr; exacts [hbd (m + 1) (by omega), hexp_bd m hτ]
        _ = (2 * Real.pi * C) * (((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by
          rw [show ((m + 1 : ℕ) : ℝ) ^ k = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (k - 1) by exact (by conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ'])]; ring
  exact hdiff.congr fun τ hτ ↦ by split_ifs with h; exacts [poincareSeries_eq_tsum_fourier hk3 hN χ hn ⟨τ, h⟩, absurd hτ h]
end Lib.HilbertGalois.Rational
