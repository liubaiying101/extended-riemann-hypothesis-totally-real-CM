module

public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.PoincareProps
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Uniform cusp bound and Petersson integrability for Poincaré series

* `exists_poincareSeries_slash_bound`: uniform bound `‖(P_{n, N, χ} ∣_k δ)(τ)‖ ≤ C · (Im τ)^{1 - k}`
  on `ModularGroup.fdo`, with `C` independent of `χ`, `n ≥ 1`, `δ ∈ SL(2, ℤ)`, and `τ ∈ fdo`.
* `integrableOn_petersson_poincare_gamma0FundDom`: integrability of `petersson k P_{n, N, χ} g`
  over `gamma0FundDom N` for any continuous `g` satisfying `‖g τ‖ · (Im τ)^{k/2} ≤ M`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped Matrix MatrixGroups ModularForm Pointwise

namespace Lib.HilbertGalois.Rational

private lemma norm_dirichletChar_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · have hpow : (χ a) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← ha.unit_spec, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hpow, norm_one])).le
  · rw [MulChar.map_nonunit χ ha, norm_zero]; exact zero_le_one

private lemma rpow_sq_half_neg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ 2) ^ (-(k : ℝ) / 2) = x ^ (-(k : ℝ)) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; ring_nf

private lemma exp_neg_two_pi_mul_le (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    Real.exp (-2 * Real.pi * y) ≤ ((Nat.factorial (k - 1) : ℝ) / (2 * Real.pi) ^ (k - 1)) * y ^ (1 - (k : ℝ)) := by
  have htay := Real.pow_div_factorial_le_exp (2 * Real.pi * y) (by positivity) (k - 1)
  have hinv : Real.exp (-2 * Real.pi * y) ≤ (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi * y) ^ (k - 1) := by
    rw [show (-2 * Real.pi * y : ℝ) = -(2 * Real.pi * y) by ring, Real.exp_neg, ← inv_div]; exact inv_anti₀ (by positivity) htay
  have hy_pow : y ^ (1 - (k : ℝ)) = (y ^ (k - 1))⁻¹ := by
    rw [show (1 - (k : ℝ) : ℝ) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]; ring, Real.rpow_neg hy.le, Real.rpow_natCast]
  exact hinv.trans_eq (by rw [hy_pow, mul_pow]; ring)

private lemma mul_rpow_neg {x : ℝ} (hx : 0 < x) (k : ℕ) : x * x ^ (-(k : ℝ)) = x ^ (1 - (k : ℝ)) :=
  (by rw [Real.rpow_one] : x * x ^ (-(k : ℝ)) = x ^ (1 : ℝ) * x ^ (-(k : ℝ))).trans (by rw [← Real.rpow_add hx, sub_eq_add_neg])

private lemma summable_add_nat_rpow {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    Summable fun m : ℕ ↦ ((m + M : ℕ) : ℝ) ^ (-(k : ℝ)) :=
  ((summable_nat_add_iff M).mpr ((Real.summable_nat_rpow_inv (p := (k : ℝ))).mpr
    (by exact_mod_cast (by omega : 1 < k)))).congr fun m ↦ by rw [Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add]

private lemma tail_nat_rpow_le {k M : ℕ} (hk3 : 3 ≤ k) (hM : 1 ≤ M) :
    ∑' m : ℕ, ((m + M : ℕ) : ℝ) ^ (-(k : ℝ)) ≤ (M : ℝ) ^ (1 - (k : ℝ)) * ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ)) := by
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun p ↦ p.1 * M + p.2.1, invFun := fun m ↦ (m / M, ⟨m % M, Nat.mod_lt m hM⟩)
      left_inv := fun ⟨r, s⟩ ↦ Prod.ext (by dsimp; rw [mul_comm r M, Nat.mul_add_div hM, Nat.div_eq_of_lt s.2, add_zero])
        (Fin.ext (by dsimp; rw [mul_comm r M, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]))
      right_inv := fun m ↦ Nat.div_add_mod' m M }
  have hrow_le : ∀ r : ℕ, ∑' s : Fin M, ((e (r, s) + M : ℕ) : ℝ) ^ (-(k : ℝ)) ≤
      (M : ℝ) * ((M : ℝ) ^ (-(k : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ))) := fun r ↦ by
    rw [tsum_fintype]
    calc ∑ s : Fin M, ((e (r, s) + M : ℕ) : ℝ) ^ (-(k : ℝ))
        ≤ ∑ _s : Fin M, (M : ℝ) ^ (-(k : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ)) := Finset.sum_le_sum fun s _ ↦ by
          have hle : (((r + 1) * M : ℕ) : ℝ) ≤ ((e (r, s) + M : ℕ) : ℝ) := by
            exact_mod_cast (show (r + 1) * M ≤ r * M + s.1 + M by rw [add_mul, one_mul]; omega)
          exact (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr (by positivity))).trans_eq
            (by push_cast; rw [mul_comm ((r : ℝ) + 1) M, Real.mul_rpow (by positivity) (by positivity)])
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr_sum : Summable fun r : ℕ ↦ (M : ℝ) * ((M : ℝ) ^ (-(k : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ))) :=
    ((summable_add_nat_rpow (by omega : 2 ≤ k) 1).mul_left _).mul_left _
  have hprod := (e.summable_iff.mpr (summable_add_nat_rpow (by omega : 2 ≤ k) M)).tsum_prod' fun _ ↦ (hasSum_fintype _).summable
  dsimp only [Function.comp_def] at hprod
  rw [← e.tsum_eq (fun m ↦ ((m + M : ℕ) : ℝ) ^ (-(k : ℝ))), hprod]
  refine ((hr_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) hrow_le).tsum_le_tsum hrow_le hr_sum).trans_eq ?_
  simp_rw [← mul_assoc, mul_rpow_neg (Nat.cast_pos.mpr hM) k, tsum_mul_left]

private lemma sum_nat_sq_add_sq_rpow_le {k : ℕ} (hk3 : 3 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2) ≤
      (1 + ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ))) * a ^ (1 - (k : ℝ)) := by
  have hk2 : -(k : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let f : ℕ → ℝ := fun m ↦ (((m + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2)
  have hf_le : ∀ m : ℕ, f m ≤ ((m + 1 : ℕ) : ℝ) ^ (-(k : ℝ)) := fun m ↦
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg a]) hk2).trans_eq (rpow_sq_half_neg (by positivity) k)
  have hf_sum : Summable f := (summable_add_nat_rpow (by omega : 2 ≤ k) 1).of_nonneg_of_le (fun _ ↦ by positivity) hf_le
  set N₀ : ℕ := Nat.floor a; rw [← hf_sum.sum_add_tsum_nat_add N₀]
  have hhead : ∑ m ∈ Finset.range N₀, f m ≤ a ^ (1 - (k : ℝ)) :=
    ((Finset.sum_le_sum fun m _ ↦ (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ)])
      hk2).trans_eq (rpow_sq_half_neg ha.le k)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (Nat.floor_le ha.le : (N₀ : ℝ) ≤ a) (by positivity)).trans_eq (mul_rpow_neg ha k))
  have htail : ∑' m : ℕ, f (m + N₀) ≤ a ^ (1 - (k : ℝ)) * ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ)) :=
    (((summable_nat_add_iff N₀).mpr hf_sum).tsum_le_tsum (fun m ↦ by simpa [Nat.add_assoc] using hf_le (m + N₀))
      (summable_add_nat_rpow (by omega : 2 ≤ k) (N₀ + 1))).trans ((tail_nat_rpow_le hk3 (Nat.succ_pos N₀)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha (by simpa using (Nat.lt_floor_add_one a).le)
          (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3])) (tsum_nonneg fun _ ↦ by positivity)))
  linarith

private lemma sum_int_denom_le {k : ℕ} (hk3 : 3 ≤ k) {τ : UpperHalfPlane}
    (hτ : τ ∈ ModularGroup.fdo) {c : ℤ} (hc : c ≠ 0) :
    ∑' d : ℤ, ‖(c : ℂ) * (τ : ℂ) + (d : ℂ)‖ ^ (-(k : ℤ)) ≤
      (6 + 2 * ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ))) * (|(c : ℝ)| * τ.im) ^ (1 - (k : ℝ)) := by
  let a : ℝ := |(c : ℝ)| * τ.im; have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hy_half : (1 / 2 : ℝ) < τ.im := by have := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ; nlinarith [τ.im_pos]
  have ha_half : (1 / 2 : ℝ) < a := by nlinarith [mul_le_mul_of_nonneg_right hc1 τ.im_pos.le]
  have ha_pos : 0 < a := by linarith
  have hk2 : -(k : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let m₀ : ℤ := ⌊(c : ℝ) * τ.re⌋; let u : ℝ := Int.fract ((c : ℝ) * τ.re)
  have hu0 : 0 ≤ u := Int.fract_nonneg _; have hu1 : u < 1 := Int.fract_lt_one _
  let g : ℤ → ℝ := fun n ↦ (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2)
  have he_reindex : ∑' d : ℤ, ‖(c : ℂ) * (τ : ℂ) + (d : ℂ)‖ ^ (-(k : ℤ)) = ∑' n : ℤ, g n := by
    rw [← (Equiv.subRight m₀).tsum_eq]; refine tsum_congr fun n ↦ ?_; simp only [Equiv.subRight_apply]
    have hnormSq : ‖(c : ℂ) * (τ : ℂ) + ((n - m₀ : ℤ) : ℂ)‖ ^ 2 = ((n : ℝ) + u) ^ 2 + a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((c : ℂ) * (τ : ℂ) + ((n - m₀ : ℤ) : ℂ)).re = (n : ℝ) + u := by
        simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_re, zero_mul, sub_zero, Int.cast_sub, Complex.sub_re]
        rw [show u = (c : ℝ) * τ.re - m₀ from rfl]; ring
      have him : ((c : ℂ) * (τ : ℂ) + ((n - m₀ : ℤ) : ℂ)).im = (c : ℝ) * τ.im := by simp
      rw [hre, him, ← sq, ← sq, mul_pow, ← sq_abs (c : ℝ), ← mul_pow]
    rw [← Real.rpow_intCast _ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast, show -(k : ℝ) = (2 : ℝ) * (-(k : ℝ) / 2) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnormSq]
  have hg_pos_b : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2) := fun m ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by
      have hsq := sq_le_sq' (by linarith : -(((m + 1 : ℕ) : ℝ) + u) ≤ ((m + 1 : ℕ) : ℝ)) (by linarith); push_cast at hsq ⊢; linarith) hk2
  have hg_neg_b : ∀ m : ℕ, g (-(m + 2 : ℤ)) ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2) := fun m ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by
      have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((-(m + 2 : ℤ) : ℝ) + u) ^ 2 := by
        rw [← neg_sq ((-(m + 2 : ℤ) : ℝ) + u)]; exact sq_le_sq' (by push_cast; linarith) (by push_cast; linarith)
      push_cast at hsq ⊢; linarith) hk2
  have hf_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ (-(k : ℝ) / 2) :=
    (summable_add_nat_rpow (by omega : 2 ≤ k) 1).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg a]) hk2).trans_eq (rpow_sq_half_neg (by positivity) k)
  have hsum_pos := hf_sum.of_nonneg_of_le (fun _ ↦ by positivity) hg_pos_b
  have hsum_neg2 := hf_sum.of_nonneg_of_le (fun _ ↦ by positivity) hg_neg_b
  have hsum_nat : Summable fun n : ℕ ↦ g (n : ℤ) := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ g (n : ℤ))).mp hsum_pos
  have hsum_neg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) :=
    (summable_nat_add_iff 1 (f := fun m : ℕ ↦ g (-(m + 1 : ℤ)))).mp (hsum_neg2.congr fun m ↦ by congr 1)
  have hsplit : ∑' n : ℤ, g n = g 0 + g (-1) + (∑' m : ℕ, g ((m + 1 : ℕ) : ℤ)) + ∑' m : ℕ, g (-(m + 2 : ℤ)) := by
    have hnat : ∑' n : ℕ, g (n : ℤ) = g 0 + ∑' m : ℕ, g ((m + 1 : ℕ) : ℤ) := by rw [hsum_nat.tsum_eq_zero_add, Nat.cast_zero]
    have hneg : ∑' m : ℕ, g (-(m + 1 : ℤ)) = g (-1) + ∑' m : ℕ, g (-(m + 2 : ℤ)) := by
      rw [hsum_neg.tsum_eq_zero_add, Nat.cast_zero, zero_add]
      exact congrArg (g (-1) + ·) (tsum_congr fun m ↦ congrArg g (by push_cast; ring))
    rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hnat, hneg]; ring
  have hg_le_ak : ∀ n : ℤ, g n ≤ 2 * a ^ (1 - (k : ℝ)) := fun n ↦ by
    have hinv : a⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ ha_pos]; linarith
    calc g n ≤ (a ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ((n : ℝ) + u)]) hk2
      _ = a ^ (-(k : ℝ)) := rpow_sq_half_neg ha_pos.le k
      _ = a⁻¹ * a ^ (1 - (k : ℝ)) := by rw [← Real.rpow_neg_one a, ← Real.rpow_add ha_pos]; ring_nf
      _ ≤ 2 * a ^ (1 - (k : ℝ)) := mul_le_mul_of_nonneg_right hinv (by positivity)
  have htp := (hsum_pos.tsum_le_tsum hg_pos_b hf_sum).trans (sum_nat_sq_add_sq_rpow_le hk3 ha_pos)
  have htn := (hsum_neg2.tsum_le_tsum hg_neg_b hf_sum).trans (sum_nat_sq_add_sq_rpow_le hk3 ha_pos)
  rw [he_reindex, hsplit]; linarith [hg_le_ak 0, hg_le_ak (-1)]

private lemma poincareRow_bottom_eq {N : ℕ} (p : PoincareRow N) :
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1.1 : ℤ)) ∧ ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2) := by
  by_cases h : p.1.1 = 0 <;> [have hp := p.2.resolve_right (fun _ ↦ by omega); skip] <;> simp [poincareMatrix, *]

private lemma injective_poincareRow_mul_bottom {N : ℕ} (δ : SL(2, ℤ)) :
    Function.Injective (fun p : PoincareRow N ↦ (((poincareMatrix p * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
        ((poincareMatrix p * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) := by
  intro p₁ p₂ h; have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have hdet := Matrix.SpecialLinearGroup.det_coe δ; rw [Matrix.det_fin_two] at hdet
  have hr0 : (poincareMatrix p₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (poincareMatrix p₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by linear_combination (δ 1 1) * h0 - (δ 1 0) * h1 - ((poincareMatrix p₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 - (poincareMatrix p₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * hdet
  have hr1 : (poincareMatrix p₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (poincareMatrix p₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by linear_combination -(δ 0 1) * h0 + (δ 0 0) * h1 - ((poincareMatrix p₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - (poincareMatrix p₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * hdet
  exact Subtype.ext (Prod.ext (Int.ofNat.inj ((poincareRow_bottom_eq p₁).1.symm.trans (hr0.trans (poincareRow_bottom_eq p₂).1)))
    ((poincareRow_bottom_eq p₁).2.symm.trans (hr1.trans (poincareRow_bottom_eq p₂).2)))

private lemma poincareTerm_slash_norm_le {k N : ℕ} (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    {n : ℕ} (hn : 1 ≤ n) (δ : SL(2, ℤ)) (τ : UpperHalfPlane) (p : PoincareRow N) :
    ‖(((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) + ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
      poincareTerm k N (⇑χ) n p (δ • τ)‖ ≤
      let M := poincareMatrix p * δ
      if (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 then Real.exp (-2 * Real.pi * τ.im)
      else ‖(((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) + ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ))‖ ^ (-(k : ℤ)) := by
  have : NeZero N := ⟨by omega⟩; set M : SL(2, ℤ) := poincareMatrix p * δ
  have hden_δ : ((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ δ) τ
  have hM_mul : ∀ j : Fin 2, (M : Matrix (Fin 2) (Fin 2) ℤ) 1 j =
      (p.1.1 : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 j + p.1.2 * (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 j := fun j ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (poincareRow_bottom_eq p).1, (poincareRow_bottom_eq p).2]
  have hcocycle : ((M 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((M 1 1 : ℤ) : ℂ) =
      ((p.1.1 : ℂ) * ((δ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) * (((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp only [eq_intCast, Complex.ofReal_intCast]
    rw [eq_comm, add_mul, mul_assoc (p.1.1 : ℂ), div_mul_cancel₀ _ hden_δ, hM_mul 0, hM_mul 1]; push_cast; ring
  have hnorm_pow : ‖(((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)) ^ (-(k : ℤ)) *
      ((p.1.1 : ℂ) * ((δ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ))‖ =
      ‖((M 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((M 1 1 : ℤ) : ℂ)‖ ^ (-(k : ℤ)) := by rw [mul_comm, ← mul_zpow, ← hcocycle, norm_zpow]
  have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • (δ • τ) : UpperHalfPlane) : ℂ))‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * (M • τ).im) := by rw [← mul_smul, Complex.norm_exp]; congr 1; simp [M, Complex.mul_re, Complex.mul_im]
  have hterm_norm : ‖(((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) + ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
      poincareTerm k N (⇑χ) n p (δ • τ)‖ ≤ ‖((M 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((M 1 1 : ℤ) : ℂ)‖ ^ (-(k : ℤ)) * Real.exp (-2 * Real.pi * (n : ℝ) * (M • τ).im) := by
    unfold poincareTerm
    rw [show (((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)) ^ (-(k : ℤ)) * (starRingEnd ℂ (χ (p.1.2 : ZMod N)) *
        ((p.1.1 : ℂ) * ((δ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • (δ • τ) : UpperHalfPlane) : ℂ))) =
        starRingEnd ℂ (χ (p.1.2 : ZMod N)) * ((((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)) ^ (-(k : ℤ)) *
          ((p.1.1 : ℂ) * ((δ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ))) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • (δ • τ) : UpperHalfPlane) : ℂ)) by ring,
      norm_mul, norm_mul, hnorm_pow, hnorm_exp, Complex.norm_conj]
    have := norm_dirichletChar_le_one χ (p.1.2 : ZMod N)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (Real.exp_pos _).le).trans_eq (by rw [one_mul])
  refine hterm_norm.trans ?_; dsimp only; split_ifs with hM0
  · have hdet : (M 0 0 : ℤ) * (M 1 1 : ℤ) = 1 := by
      have := Matrix.SpecialLinearGroup.det_coe M; rw [Matrix.det_fin_two, hM0, mul_zero, sub_zero] at this; exact this
    have hden_norm : ‖((M 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((M 1 1 : ℤ) : ℂ)‖ = 1 := by
      rcases (Int.eq_one_or_neg_one_of_mul_eq_one' hdet).imp (·.2) (·.2) with h | h <;> simp [hM0, h]
    have him_eq : (M • τ).im = τ.im := by
      rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq,
        show ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) M)) τ‖ = 1 from
          by simpa [UpperHalfPlane.denom] using hden_norm, one_pow, div_one]
    rw [hden_norm, one_zpow, one_mul, him_eq]
    have hle := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by exact_mod_cast hn) (by positivity : 0 ≤ 2 * Real.pi * τ.im)
    exact Real.exp_le_exp.mpr (by linarith)
  · have hexp_le : Real.exp (-2 * Real.pi * (n : ℝ) * (M • τ).im) ≤ 1 := Real.exp_le_one_iff.mpr
      (by rw [show (-2 * Real.pi * (n : ℝ) * (M • τ).im) = -(2 * Real.pi * (n : ℝ) * (M • τ).im) by ring]
          exact neg_nonpos.mpr (by have := (M • τ).im_pos; positivity))
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)

/-- Uniform cusp decay `‖(P_{n, N, χ} ∣_k δ)(τ)‖ ≤ C · (Im τ)^{1 - k}` on `ModularGroup.fdo`,
with `C > 0` independent of `χ`, `n ≥ 1`, `δ ∈ SL(2, ℤ)`, and `τ ∈ fdo`. -/
theorem exists_poincareSeries_slash_bound {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : DirichletCharacter ℂ N) (n : ℕ), 1 ≤ n →
      ∀ (δ : SL(2, ℤ)) (τ : UpperHalfPlane), τ ∈ ModularGroup.fdo →
        ‖(((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
            ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
          poincareSeries k N (⇑χ) n (δ • τ)‖ ≤ C * τ.im ^ (1 - (k : ℝ)) := by
  let Zk : ℝ := ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(k : ℝ)); let Zk1 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (1 - (k : ℝ))
  let C₁ : ℝ := (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi) ^ (k - 1); let C₂ : ℝ := 2 * (6 + 2 * Zk) * Zk1
  have : 0 ≤ Zk := tsum_nonneg fun _ ↦ (by positivity); have : 0 ≤ Zk1 := tsum_nonneg fun _ ↦ (by positivity); have : 0 < C₁ := by positivity
  refine ⟨2 * C₁ + C₂, by positivity, fun χ n hn δ τ hτ ↦ ?_⟩
  set j : ℂ := ((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)
  have hsum_P := (summable_norm_poincareTerm hk3 hN χ hn (δ • τ)).of_norm
  have hsum_jP : Summable fun p : PoincareRow N ↦ ‖j ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (δ • τ)‖ := by
    simpa only [norm_mul] using (summable_norm_poincareTerm hk3 hN χ hn (δ • τ)).mul_left ‖j ^ (-(k : ℤ))‖
  have hrewrite := (hsum_P.tsum_mul_left (j ^ (-(k : ℤ)))).symm
  let φ : PoincareRow N → ℤ × ℤ := fun p ↦ (((poincareMatrix p * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
    ((poincareMatrix p * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
  let g0 : PoincareRow N → ℝ := fun p ↦ if (φ p).1 = 0 then Real.exp (-2 * Real.pi * τ.im) else 0
  let F : ℤ × ℤ → ℝ := fun cd ↦ if cd.1 = 0 then 0 else ‖(cd.1 : ℂ) * (τ : ℂ) + (cd.2 : ℂ)‖ ^ (-(k : ℤ))
  have hF_sum : Summable F :=
    (((EisensteinSeries.summable_one_div_norm_rpow (k := (k : ℝ)) (by exact_mod_cast (by omega : 2 < k))).comp_injective
      (fun a b h ↦ Prod.ext (congrFun h 0) (congrFun h 1) : Function.Injective (fun cd : ℤ × ℤ ↦ (![cd.1, cd.2] : Fin 2 → ℤ)))).mul_left
      ((EisensteinSeries.r τ) ^ (-(k : ℝ)))).of_nonneg_of_le
      (fun cd ↦ by dsimp [F]; split_ifs; exact le_rfl; exact zpow_nonneg (norm_nonneg _) _) fun cd ↦ by
        dsimp [F]; split_ifs
        · exact mul_nonneg (Real.rpow_nonneg (EisensteinSeries.r_pos τ).le _) (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [show ‖(cd.1 : ℂ) * (τ : ℂ) + (cd.2 : ℂ)‖ ^ (-(k : ℤ)) =
              ‖((![cd.1, cd.2] 0 : ℤ) : ℂ) * (τ : ℂ) + (![cd.1, cd.2] 1 : ℤ)‖ ^ (-(k : ℝ)) by rw [← Real.rpow_intCast]; simp]
          exact EisensteinSeries.summand_bound τ (by positivity) ![cd.1, cd.2]
  let S₀ : Set (PoincareRow N) := { p | (φ p).1 = 0 }
  have hS₀_sub : φ '' S₀ ⊆ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
    rintro cd ⟨p, hp, rfl⟩; have hp0 : ((poincareMatrix p * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := hp
    have hdet := Matrix.SpecialLinearGroup.det_coe (poincareMatrix p * δ); rw [Matrix.det_fin_two, hp0, mul_zero, sub_zero] at hdet
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (Int.eq_one_or_neg_one_of_mul_eq_one' hdet).imp (fun h ↦ Prod.ext hp0 h.2) (fun h ↦ Prod.ext hp0 h.2)
  have hS₀_fin : S₀.Finite := Set.finite_coe_iff.mp (Finite.of_injective
    (fun p : S₀ ↦ (⟨φ p.1, hS₀_sub ⟨p.1, p.2, rfl⟩⟩ : ({(0, 1), (0, -1)} : Finset (ℤ × ℤ))))
    fun a b h ↦ Subtype.ext (injective_poincareRow_mul_bottom δ (congrArg Subtype.val h)))
  have hg0_sum : Summable g0 := summable_of_ne_finset_zero (s := hS₀_fin.toFinset) fun p hp ↦ by simp [g0, show (φ p).1 ≠ 0 by simpa [S₀] using hp]
  have hg0_bound : ∑' p : PoincareRow N, g0 p ≤ 2 * (C₁ * τ.im ^ (1 - (k : ℝ))) := by
    have hcard : hS₀_fin.toFinset.card ≤ 2 := (Finset.card_le_card_of_injOn φ (fun p hp ↦ hS₀_sub ⟨p, by simpa using hp, rfl⟩)
      fun _ _ _ _ h ↦ injective_poincareRow_mul_bottom δ h).trans Finset.card_le_two
    rw [tsum_eq_sum (s := hS₀_fin.toFinset) fun p hp ↦ by simp [g0, show (φ p).1 ≠ 0 by simpa [S₀] using hp],
      Finset.sum_congr rfl fun p hp ↦ show g0 p = Real.exp (-2 * Real.pi * τ.im) by simp [g0, show (φ p).1 = 0 by simpa [S₀] using hp],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hcard) (exp_neg_two_pi_mul_le k (by omega) τ.im_pos) (Real.exp_pos _).le (by positivity)
  have hF_comp_sum : Summable (fun p : PoincareRow N ↦ F (φ p)) := hF_sum.comp_injective (injective_poincareRow_mul_bottom δ)
  have hF_bound : ∑' p : PoincareRow N, F (φ p) ≤ C₂ * τ.im ^ (1 - (k : ℝ)) := by
    have h1 := hF_comp_sum.tsum_le_tsum_of_inj φ (injective_poincareRow_mul_bottom δ)
      (fun _ _ ↦ by dsimp [F]; split_ifs <;> positivity) (fun _ ↦ le_rfl) hF_sum
    have h2 := hF_sum.tsum_prod' fun _ ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
    have hZk1_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - (k : ℝ)) :=
      (summable_add_nat_rpow (by omega : 2 ≤ k - 1) 1).congr fun m ↦ by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring_nf
    let absR : ℤ → ℝ := fun c ↦ if c = 0 then 0 else |(c : ℝ)| ^ (1 - (k : ℝ))
    have habs_succ : ∀ m : ℕ, absR ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℝ) ^ (1 - (k : ℝ)) := fun m ↦ by
      dsimp only [absR]; split_ifs with h; · omega
      · rw [Int.cast_natCast, abs_of_pos (by positivity)]
    have habs_neg : ∀ m : ℕ, absR (-(m + 1 : ℤ)) = ((m + 1 : ℕ) : ℝ) ^ (1 - (k : ℝ)) := fun m ↦ by
      dsimp only [absR]; split_ifs with h; · omega
      · rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos (by positivity)]; norm_cast
    have habsR_pos : Summable fun m : ℕ ↦ absR m := (summable_nat_add_iff 1 (f := fun m : ℕ ↦ absR m)).mp (hZk1_sum.congr fun m ↦ (habs_succ m).symm)
    have habsR_neg : Summable fun m : ℕ ↦ absR (-(m + 1 : ℤ)) := hZk1_sum.congr fun m ↦ (habs_neg m).symm
    have habsR_eq : ∑' c : ℤ, absR c = 2 * Zk1 := by
      have hp : ∑' m : ℕ, absR m = Zk1 := by rw [habsR_pos.tsum_eq_zero_add, show absR (0 : ℕ) = 0 by simp [absR], zero_add]; exact tsum_congr habs_succ
      rw [tsum_of_nat_of_neg_add_one habsR_pos habsR_neg, hp, tsum_congr habs_neg]; ring
    have hrow_sum := ((Summable.of_nat_of_neg_add_one habsR_pos habsR_neg).mul_left (6 + 2 * Zk)).mul_right (τ.im ^ (1 - (k : ℝ)))
    have hcol' : ∀ c : ℤ, ∑' d : ℤ, F (c, d) ≤ (6 + 2 * Zk) * absR c * τ.im ^ (1 - (k : ℝ)) := fun c ↦ by
      by_cases hc : c = 0
      · simp [F, absR, hc]
      · simp only [F, absR, hc, ↓reduceIte]; exact (sum_int_denom_le hk3 hτ hc).trans_eq (by rw [Real.mul_rpow (abs_nonneg _) τ.im_pos.le]; ring)
    have hF_col_sum := hrow_sum.of_nonneg_of_le (fun c ↦ tsum_nonneg fun _ ↦ by dsimp [F]; split_ifs <;> positivity) hcol'
    calc ∑' p : PoincareRow N, F (φ p) ≤ ∑' c : ℤ, ∑' d : ℤ, F (c, d) := h1.trans h2.le
      _ ≤ ∑' c : ℤ, (6 + 2 * Zk) * absR c * τ.im ^ (1 - (k : ℝ)) := hF_col_sum.tsum_le_tsum hcol' hrow_sum
      _ = C₂ * τ.im ^ (1 - (k : ℝ)) := by rw [tsum_mul_right, tsum_mul_left, habsR_eq]; dsimp [C₂]; ring
  have hle_sum : ∑' p : PoincareRow N, ‖j ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (δ • τ)‖ ≤ ∑' p : PoincareRow N, (g0 p + F (φ p)) :=
    hsum_jP.tsum_le_tsum (fun p ↦ by
      have hp := poincareTerm_slash_norm_le (k := k) hN χ hn δ τ p; dsimp [g0, F, φ, j] at hp ⊢; split_ifs at hp ⊢ <;> linarith) (hg0_sum.add hF_comp_sum)
  calc ‖j ^ (-(k : ℤ)) * poincareSeries k N (⇑χ) n (δ • τ)‖
      = ‖∑' p : PoincareRow N, j ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (δ • τ)‖ := by rw [← hrewrite]; rfl
    _ ≤ ∑' p : PoincareRow N, ‖j ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (δ • τ)‖ := norm_tsum_le_tsum_norm hsum_jP
    _ ≤ (∑' p : PoincareRow N, g0 p) + ∑' p : PoincareRow N, F (φ p) := hle_sum.trans_eq (hg0_sum.tsum_add hF_comp_sum)
    _ ≤ (2 * C₁ + C₂) * τ.im ^ (1 - (k : ℝ)) := by linarith

private lemma continuous_poincareSeries {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) : Continuous (poincareSeries k N (⇑χ) n) := by
  have _ := hn; have : NeZero N := ⟨by omega⟩; rw [continuous_iff_continuousAt]; intro τ₀
  let A : ℝ := |τ₀.re| + 1; let B : ℝ := τ₀.im / 2; have hB : 0 < B := half_pos τ₀.im_pos
  have hinj : Function.Injective (fun p : PoincareRow N ↦ (![(p.1.1 : ℤ), p.1.2] : Fin 2 → ℤ)) :=
    fun _ _ h ↦ Subtype.ext (Prod.ext (Int.ofNat.inj (congrFun h 0)) (congrFun h 1))
  let M : PoincareRow N → ℝ := fun p ↦ (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩) ^ (-(k : ℝ)) * ‖![(p.1.1 : ℤ), p.1.2]‖ ^ (-(k : ℝ))
  have hM_sum : Summable M := ((EisensteinSeries.summable_one_div_norm_rpow (k := (k : ℝ)) (by exact_mod_cast (by omega : 2 < k))).comp_injective hinj).mul_left _
  have hterm_cont : ∀ p : PoincareRow N, Continuous (fun τ : UpperHalfPlane ↦ poincareTerm k N (⇑χ) n p τ) := fun p ↦ by
    have hden_ne : ∀ τ : UpperHalfPlane, (p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ) ≠ 0 := fun τ hzero ↦ by
      by_cases h0 : p.1.1 = 0
      · have hp := p.2.resolve_right (fun _ ↦ by omega); rw [h0, hp.2] at hzero; simp at hzero
      · have : (p.1.1 : ℝ) * τ.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hzero
        linarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) τ.im_pos]
    have hsmul_cont : Continuous (fun τ : UpperHalfPlane ↦ ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)) :=
      UpperHalfPlane.continuous_coe.comp (by change Continuous (fun τ : UpperHalfPlane ↦ Matrix.SpecialLinearGroup.mapGL ℝ (poincareMatrix p) • τ); exact continuous_const_smul _)
    unfold poincareTerm
    exact (Continuous.mul continuous_const (Continuous.zpow₀ ((continuous_const.mul UpperHalfPlane.continuous_coe).add
      continuous_const) _ fun τ ↦ Or.inl (hden_ne τ))).mul (Complex.continuous_exp.comp (continuous_const.mul hsmul_cont))
  have hbound : ∀ p : PoincareRow N, ∀ τ ∈ UpperHalfPlane.verticalStrip A B, ‖poincareTerm k N (⇑χ) n p τ‖ ≤ M p := fun p τ hτ ↦ by
    unfold poincareTerm; rw [norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_exp]
    have h2 : Real.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)).re ≤ 1 := Real.exp_le_one_iff.mpr <| by
      rw [show (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)).re =
          -(2 * Real.pi * (n : ℝ) * (poincareMatrix p • τ).im) by simp [Complex.mul_re, Complex.mul_im]]
      exact neg_nonpos.mpr (by have hz := (poincareMatrix p • τ).im_pos; positivity)
    have h3 : ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) ≤ M p := by
      rw [show ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) =
          ‖((![(p.1.1 : ℤ), p.1.2] 0 : ℤ) : ℂ) * (τ : ℂ) + (![(p.1.1 : ℤ), p.1.2] 1 : ℤ)‖ ^ (-(k : ℝ)) by rw [← Real.rpow_intCast]; simp]
      exact EisensteinSeries.summand_bound_of_mem_verticalStrip (by positivity) ![(p.1.1 : ℤ), p.1.2] hB hτ
    have h1 := norm_dirichletChar_le_one χ (p.1.2 : ZMod N)
    exact (by gcongr : _ ≤ 1 * ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) * 1).trans (by simpa only [one_mul, mul_one] using h3)
  refine (continuousOn_tsum (fun p ↦ (hterm_cont p).continuousOn) hM_sum hbound).continuousAt (mem_nhds_iff.mpr
    ⟨{ τ : UpperHalfPlane | |τ.re| < A ∧ B < τ.im }, fun _ hτ ↦ ⟨hτ.1.le, hτ.2.le⟩,
      (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im), ⟨by dsimp [A]; linarith, by dsimp [B]; linarith [τ₀.im_pos]⟩⟩)

/-- Integrability of `petersson k (poincareSeries k N χ n) g` over `gamma0FundDom N` (`3 ≤ k`). -/
theorem integrableOn_petersson_poincare_gamma0FundDom {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) {g : UpperHalfPlane → ℂ}
    (hg_cont : Continuous g)
    (hg_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : UpperHalfPlane, ‖g τ‖ * τ.im ^ ((k : ℝ) / 2) ≤ M) :
    IntegrableOn (UpperHalfPlane.petersson (k : ℤ) (poincareSeries k N (⇑χ) n) g)
      (gamma0FundDom N) := by
  have : NeZero N := ⟨by omega⟩; have : (CongruenceSubgroup.Gamma0 N).withCenter.FiniteIndex := (CongruenceSubgroup.Gamma0_is_congruence N).withCenter.finiteIndex
  have : Finite (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter) := Subgroup.finite_quotient_of_finiteIndex
  unfold gamma0FundDom; rw [integrableOn_finite_iUnion]; intro q; set δ : SL(2, ℤ) := (q.out : SL(2, ℤ))⁻¹
  rw [ModularGroup.sl_smul_set, ← Set.image_smul, (measurePreserving_smul (δ : GL (Fin 2) ℝ) volume).integrableOn_image (measurableEmbedding_const_smul (δ : GL (Fin 2) ℝ))]
  have hmeas : AEStronglyMeasurable ((UpperHalfPlane.petersson (k : ℤ) (poincareSeries k N (⇑χ) n) g) ∘
        fun τ : UpperHalfPlane ↦ (δ : GL (Fin 2) ℝ) • τ) (volume.restrict ModularGroup.fdo) :=
    ((UpperHalfPlane.petersson_continuous (k : ℤ) (continuous_poincareSeries hk3 hN χ hn) hg_cont).comp (continuous_const_smul _)).aestronglyMeasurable.restrict
  obtain ⟨C, hC_pos, hC⟩ := exists_poincareSeries_slash_bound hk3 hN; obtain ⟨M, hM_nn, hM⟩ := hg_bd
  refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono ModularGroup.fdo_subset_fd) ModularGroup.volume_fd_lt_top) hmeas ((C * M) * (1 / 2 : ℝ) ^ (1 - (k : ℝ) / 2)) ?_
  filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
  simp only [Function.comp_apply, ← ModularGroup.sl_moeb, ← UpperHalfPlane.petersson_slash_SL (k : ℤ) (poincareSeries k N (⇑χ) n) g δ τ]
  have hnorm_pet : ‖UpperHalfPlane.petersson (k : ℤ) ((poincareSeries k N (⇑χ) n) ∣[(k : ℤ)] δ) (g ∣[(k : ℤ)] δ) τ‖ =
      ‖((poincareSeries k N (⇑χ) n) ∣[(k : ℤ)] δ) τ‖ * ‖(g ∣[(k : ℤ)] δ) τ‖ * τ.im ^ (k : ℝ) := by
    simp only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, ← Real.rpow_intCast, Int.cast_natCast]
  have hf_slash : ‖((poincareSeries k N (⇑χ) n) ∣[(k : ℤ)] δ) τ‖ ≤ C * τ.im ^ (1 - (k : ℝ)) := by rw [ModularForm.SL_slash_apply, mul_comm]; simpa [UpperHalfPlane.denom] using hC χ n hn δ τ hτ
  have hg_slash : ‖(g ∣[(k : ℤ)] δ) τ‖ ≤ M * τ.im ^ (-(k : ℝ) / 2) := by
    rw [ModularForm.SL_slash_apply, norm_mul, norm_zpow]; set jδ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ δ) τ
    have him_smul : (δ • τ).im = τ.im / ‖jδ‖ ^ 2 := by rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]; rfl
    have hden_pos : 0 < ‖jδ‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ δ) τ)
    have hpow_eq : (δ • τ).im ^ ((k : ℝ) / 2) = τ.im ^ ((k : ℝ) / 2) * ‖jδ‖ ^ (-(k : ℝ)) := by
      rw [him_smul, div_eq_mul_inv, Real.mul_rpow τ.im_pos.le (inv_nonneg.mpr (sq_nonneg _)), Real.inv_rpow (sq_nonneg _),
        ← Real.rpow_natCast ‖jδ‖ 2, ← Real.rpow_mul hden_pos.le, ← Real.rpow_neg hden_pos.le]; congr 2; ring
    have hg_d := hM (δ • τ); rw [hpow_eq] at hg_d
    have him_mul : τ.im ^ ((k : ℝ) / 2) * τ.im ^ (-(k : ℝ) / 2) = 1 := by rw [← Real.rpow_add τ.im_pos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    change ‖g (δ • τ)‖ * ‖jδ‖ ^ (-(k : ℤ)) ≤ _
    rw [show ‖g (δ • τ)‖ * ‖jδ‖ ^ (-(k : ℤ)) = (‖g (δ • τ)‖ * (τ.im ^ ((k : ℝ) / 2) * ‖jδ‖ ^ (-(k : ℝ)))) * τ.im ^ (-(k : ℝ) / 2) by
      rw [← Real.rpow_intCast _ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast, show ‖g (δ • τ)‖ * ‖jδ‖ ^ (-(k : ℝ)) =
        ‖g (δ • τ)‖ * ‖jδ‖ ^ (-(k : ℝ)) * (τ.im ^ ((k : ℝ) / 2) * τ.im ^ (-(k : ℝ) / 2)) by rw [him_mul, mul_one]]; ring]
    exact mul_le_mul_of_nonneg_right hg_d (by positivity)
  have hy_half : (1 / 2 : ℝ) < τ.im := by have := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ; nlinarith [τ.im_pos]
  rw [hnorm_pet]
  refine ((mul_le_mul (mul_le_mul hf_slash hg_slash (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hy_half.le (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3])) (mul_nonneg hC_pos.le hM_nn))
  rw [show τ.im ^ (1 - (k : ℝ) / 2) = τ.im ^ (1 - (k : ℝ)) * τ.im ^ (-(k : ℝ) / 2) * τ.im ^ (k : ℝ) by
    rw [← Real.rpow_add τ.im_pos, ← Real.rpow_add τ.im_pos]; congr 1; ring]; ring

end Lib.HilbertGalois.Rational
