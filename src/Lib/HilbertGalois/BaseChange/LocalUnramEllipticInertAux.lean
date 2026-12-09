module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Helpers for inert-elliptic twisted-conjugation descent

Provides the building blocks for `elliptic_exists_twisted_conj_inert`:
* `elliptic_inert_principal_norm_step`: one-step lift in `1 + π_u^k (𝓞_w · 1 + 𝓞_w · M_w)`;
* `elliptic_inert_norm_lift_principal`: Cauchy lift in `1 + π_u^d (𝓞_w · 1 + 𝓞_w · M_w)`;
* `elliptic_inert_hilbert90_span`: Hilbert 90 inside the elliptic subalgebra `L_w · 1 + L_w · M_w`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramEllipticInertAux

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private lemma val_mul_le_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {a b : K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' ha hb
private lemma val_add_le_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {a b : K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a + b) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le ha hb)
private lemma val_sub_le_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {a b : K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le ha hb)
private lemma map_trace_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : M2 R) : (M.map φ).trace = φ M.trace ∧ (M.map φ).det = φ M.det := ⟨by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two]⟩
private lemma val_pi_pow (u : New.FinPlace F) (n : ℕ) : Valued.v ((New.uniformizer u).val ^ n) = WithZero.exp (-(n : ℤ)) := by rw [map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
private lemma span_det {R : Type*} [CommRing R] (M : M2 R) (a b : R) : (a • (1 : M2 R) + b • M).det = a ^ 2 + a * b * M.trace + b ^ 2 * M.det := by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
private lemma span_mul {R : Type*} [CommRing R] (M : M2 R) (a₁ b₁ a₂ b₂ : R) : (a₁ • (1 : M2 R) + b₁ • M) * (a₂ • (1 : M2 R) + b₂ • M) = (a₁ * a₂ - b₁ * b₂ * M.det) • (1 : M2 R) + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * M.trace) • M := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
private lemma span_comm {R : Type*} [CommRing R] (M : M2 R) (a₁ b₁ a₂ b₂ : R) : (a₁ • (1 : M2 R) + b₁ • M) * (a₂ • (1 : M2 R) + b₂ • M) = (a₂ • (1 : M2 R) + b₂ • M) * (a₁ • (1 : M2 R) + b₁ • M) := by rw [span_mul, span_mul]; congr 2 <;> ring
private lemma cayley_hamilton_fin2 {R : Type*} [CommRing R] (A : M2 R) : A * (A.trace • (1 : M2 R) - A) = A.det • (1 : M2 R) := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
private lemma span_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : M2 R) (a b : R) : (a • (1 : M2 R) + b • M).map φ = φ a • (1 : M2 S) + φ b • M.map φ := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma aeval_map_mat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (B : M2 R) (Q : Polynomial R) :
    Polynomial.aeval (B.map φ) (Q.map φ) = (Polynomial.aeval B Q).map φ := by
  induction Q using Polynomial.induction_on' with
  | add f g ihf ihg => rw [Polynomial.map_add, map_add, ihf, ihg, map_add, Matrix.map_add _ (map_add φ)]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hpow (m : ℕ) : (B.map φ) ^ m = (B ^ m).map φ := by
      induction m with | zero => exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp | succ m ihm =>
        rw [pow_succ, pow_succ, ihm]; exact Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hpow]; exact Matrix.ext fun i j ↦ by simp

private lemma span_pow_mem_int {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {M : M2 K} (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) {c r : K} (hc : Valued.v c ≤ 1) (hr : Valued.v r ≤ 1) (m : ℕ) :
    ∃ a b : K, Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 ∧ (c • (1 : M2 K) + r • M) ^ m = a • (1 : M2 K) + b • M := by
  induction m with | zero => exact ⟨1, 0, by simp, by simp, by simp⟩ | succ m ih =>
    rcases ih with ⟨a, b, ha, hb, hm⟩; rw [pow_succ, hm, span_mul]
    exact ⟨a * c - b * r * M.det, a * r + b * c + b * r * M.trace, val_sub_le_one (val_mul_le_one ha hc) (val_mul_le_one (val_mul_le_one hb hr) hM_det),
      val_add_le_one (val_add_le_one (val_mul_le_one ha hr) (val_mul_le_one hb hc)) (val_mul_le_one (val_mul_le_one hb hr) hM_tr), rfl⟩

private lemma val_span_det_eq_one {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {M : M2 K} (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) {a b : K} (ha : Valued.v (a - 1) < 1) (hb : Valued.v b < 1) :
    Valued.v (a • (1 : M2 K) + b • M).det = 1 := by
  have ha1 : Valued.v a = 1 := by rw [show a = 1 + (a - 1) by ring, Valuation.map_add_eq_of_lt_left _ (by simpa using ha), map_one]
  have hlt : Valued.v ((a • (1 : M2 K) + b • M).det - 1) < 1 := by
    rw [show (a • (1 : M2 K) + b • M).det - 1 = (a - 1) * (a + 1) + a * b * M.trace + b ^ 2 * M.det by rw [span_det]; ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt
      (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le ha (val_add_le_one ha1.le (by simp)))
      (by rw [Valuation.map_mul, Valuation.map_mul, ha1, one_mul]; exact mul_lt_one_of_lt_of_le hb hM_tr)))
      (by rw [Valuation.map_mul, map_pow]; exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hb two_ne_zero) hM_det))
  rw [show (a • (1 : M2 K) + b • M).det = 1 + ((a • (1 : M2 K) + b • M).det - 1) by ring, Valuation.map_add_eq_of_lt_left _ (by simpa using hlt), map_one]

private lemma span_inv_mem {K : Type*} [Field K] (M : M2 K) (g : GL (Fin 2) K) (hg : ∃ a b : K, g.val = a • (1 : M2 K) + b • M) :
    ∃ a b : K, (g⁻¹).val = a • (1 : M2 K) + b • M := by
  rcases hg with ⟨a, b, hab⟩
  have h1 : g.val * (g.val.det⁻¹ • (g.val.trace • (1 : M2 K) - g.val)) = 1 := by rw [mul_smul_comm, cayley_hamilton_fin2, smul_smul, inv_mul_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero g), one_smul]
  have hinv : (g⁻¹).val = g.val.det⁻¹ • (g.val.trace • (1 : M2 K) - g.val) := by conv_lhs => rw [← mul_one (g⁻¹).val, ← h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine ⟨g.val.det⁻¹ * (a + b * M.trace), -(g.val.det⁻¹ * b), ?_⟩
  rw [hinv, hab, show (a • (1 : M2 K) + b • M).trace = 2 * a + b * M.trace by simp [Matrix.trace_fin_two]; ring]
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma locTwistedNorm_mem_span {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w) (M₀ : M2 (New.LocField w))
    (hM₀ : M₀.map τ = M₀) (n : ℕ) (g : GL (Fin 2) (New.LocField w)) (hg : ∃ a b : New.LocField w, g.val = a • (1 : M2 (New.LocField w)) + b • M₀) :
    ∃ a b : New.LocField w, (locTwistedNorm τ n g).val = a • (1 : M2 (New.LocField w)) + b • M₀ := by
  induction n with | zero => exact ⟨1, 0, by simp [locTwistedNorm]⟩ | succ n ih =>
    rcases hg with ⟨a₁, b₁, h₁⟩; rcases ih with ⟨a₂, b₂, h₂⟩; rw [locTwistedNorm, Units.val_mul, h₁, Matrix.GeneralLinearGroup.val_map_apply, h₂, span_map, hM₀, span_mul]; exact ⟨_, _, rfl⟩

private lemma locTwistedNorm_mul_of_span {w : New.FinPlace L} (τ : New.LocField w →+* New.LocField w) (M₀ : M2 (New.LocField w))
    (hM₀ : M₀.map τ = M₀) (n : ℕ) (g h : GL (Fin 2) (New.LocField w))
    (hg : ∃ a b : New.LocField w, g.val = a • (1 : M2 (New.LocField w)) + b • M₀) (hh : ∃ a b : New.LocField w, h.val = a • (1 : M2 (New.LocField w)) + b • M₀) :
    locTwistedNorm τ n (g * h) = locTwistedNorm τ n g * locTwistedNorm τ n h := by
  induction n with | zero => simp [locTwistedNorm] | succ n ih =>
    rw [locTwistedNorm, locTwistedNorm, locTwistedNorm, ih, map_mul]; obtain ⟨a₁, b₁, h₁⟩ := hh; obtain ⟨a₂, b₂, h₂⟩ := locTwistedNorm_mem_span τ M₀ hM₀ n g hg
    have hcomm : h * Matrix.GeneralLinearGroup.map τ (locTwistedNorm τ n g) = Matrix.GeneralLinearGroup.map τ (locTwistedNorm τ n g) * h :=
      Units.ext <| by rw [Units.val_mul, Units.val_mul, h₁, Matrix.GeneralLinearGroup.val_map_apply, h₂, span_map, hM₀, span_comm]
    rw [mul_assoc g h, ← mul_assoc h, hcomm, mul_assoc, ← mul_assoc g]

private lemma poly_prod_coeff_bounds {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {k : ℕ} (hk : 1 ≤ k) (s : Finset ℕ) (a : ℕ → K) (ha : ∀ i ∈ s, Valued.v (a i) ≤ WithZero.exp (-(k : ℤ))) :
    let P := ∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)
    P.coeff 0 = 1 ∧ P.coeff 1 = ∑ i ∈ s, a i ∧ ∀ m, 2 ≤ m → Valued.v (P.coeff m) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
  classical
  induction s using Finset.induction with
  | empty => intro P; simp only [P, Finset.prod_empty, Polynomial.coeff_one, Finset.sum_empty]; exact ⟨rfl, rfl, fun m hm ↦ by simp [show m ≠ 0 by omega]⟩
  | @insert j s hj ih =>
    intro P; have ha_s := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi); have haj := ha j (Finset.mem_insert_self j s)
    obtain ⟨ih0, ih1, ihm⟩ := ih ha_s; set Q := ∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)
    have hP : P = Q + Polynomial.C (a j) * (Q * Polynomial.X) := by dsimp [P, Q]; rw [Finset.prod_insert hj]; ring
    refine ⟨by simp [hP, ih0], by rw [hP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih0, ih1, Finset.sum_insert hj, mul_one, add_comm], fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rw [hP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
    refine (Valuation.map_add _ _ _).trans (max_le (ihm (n + 1) hm) ?_); rw [Valuation.map_mul]
    rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
    · rw [ih1]; exact (mul_le_mul' haj (Valuation.map_sum_le _ ha_s)).trans (by rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega)
    · exact (mul_le_of_le_one_left' (haj.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega))).trans (ihm n hn2)

private lemma coeff_sum_C_mul_X_pow {R : Type*} [CommRing R] (s : Finset ℕ) (g : ℕ → R) (n : ℕ) :
    (∑ m ∈ s, Polynomial.C (g m) * Polynomial.X ^ m).coeff n = if n ∈ s then g n else 0 := by
  classical
  induction s using Finset.induction with | empty => simp | @insert m s hm ih =>
    rw [Finset.sum_insert hm, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
    by_cases hnm : n = m
    · subst hnm; simp [hm]
    · simp [Finset.mem_insert, hnm]

private lemma norm_le_inv_pow {w : New.FinPlace L} (n : ℕ) (z : New.LocField w) (hz : Valued.v z ≤ WithZero.exp (-(n : ℤ))) : ‖z‖ ≤ ((w.q : ℝ)⁻¹) ^ n := by
  have hq_ne : (w.q : NNReal) ≠ 0 := by exact_mod_cast w.q_ne_zero
  have h_exp : ((w.q : ℝ)⁻¹) ^ n = ((WithZeroMulInt.toNNReal hq_ne (WithZero.exp (-(n : ℤ))) : NNReal) : ℝ) := by
    rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp), WithZero.log_exp]; push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [NumberField.FinitePlace.norm_def, h_exp, NNReal.coe_le_coe]; exact (WithZeroMulInt.toNNReal_strictMono (by exact_mod_cast w.one_lt_q)).monotone hz

private lemma norm_le_one_iff_v {w : New.FinPlace L} (z : New.LocField w) : ‖z‖ ≤ 1 ↔ Valued.v z ≤ 1 := by
  have hq_ne : (w.q : NNReal) ≠ 0 := by exact_mod_cast w.q_ne_zero
  rw [NumberField.FinitePlace.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe, ← map_one (WithZeroMulInt.toNNReal hq_ne),
    (WithZeroMulInt.toNNReal_strictMono (by exact_mod_cast w.one_lt_q)).le_iff_le]

/-- One-step principal norm refinement in `1 + π_u^k (𝓞_w · 1 + 𝓞_w · M_w)` (`k ≥ 1`). -/
theorem elliptic_inert_principal_norm_step {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (hM_reg : M.trace ^ 2 ≠ 4 * M.det)
    {k : ℕ} (hk : 1 ≤ k) (c_k r_k : New.LocField u) (hc_k : Valued.v c_k ≤ 1) (hr_k : Valued.v r_k ≤ 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw; let π := (New.uniformizer u).val
    ∃ (u_k : GL (Fin 2) (New.LocField w)) (x y : New.LocField w) (c' r' : New.LocField u),
      Valued.v x ≤ 1 ∧ Valued.v y ≤ 1 ∧ Valued.v c' ≤ 1 ∧ Valued.v r' ≤ 1 ∧
      u_k.val = (1 + ι (π ^ k) * x) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι (π ^ k) * y) • M.map ι ∧
      (1 + ι (π ^ k * c_k)) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + ι (π ^ k * r_k) • M.map ι =
        (locTwistedNorm σ_loc p u_k).val * ((1 + ι (π ^ (k + 1) * c')) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
          ι (π ^ (k + 1) * r') • M.map ι) := by
  let _ := hM_reg; set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw; set π := (New.uniformizer u).val
  have hπ_ne : π ≠ 0 := (New.uniformizer u).ne_zero; have hι_v := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  have hσ_pow := unram_locMap_sigma_pow σ hσ_ord hw_fix; have hσ_incl := unram_locMap_sigma_comp_incl hw σ hw_fix
  have hσ_pow_incl (i : ℕ) (z : New.LocField u) : (σ_loc ^ i) (ι z) = ι z := by induction i with | zero => rfl | succ i ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; exact RingHom.congr_fun hσ_incl z
  have hσ_v (i : ℕ) (z : New.LocField w) : Valued.v ((σ_loc ^ i) z) = Valued.v z := by induction i with | zero => rfl | succ i ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, unram_v_sigma, ih]
  obtain ⟨e, he_val, he_tr⟩ := unram_exists_trace_one hw hp hdeg hw_inert σ hσ_ord hw_fix
  set x := e * ι c_k; set y := e * ι r_k
  have hx_val : Valued.v x ≤ 1 := val_mul_le_one he_val (by rw [hι_v]; exact hc_k); have hy_val : Valued.v y ≤ 1 := val_mul_le_one he_val (by rw [hι_v]; exact hr_k)
  have hπ_lt (m : ℕ) (hm : 1 ≤ m) : Valued.v (π ^ m) < 1 := by rw [val_pi_pow, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hMw_tr : Valued.v (M.map ι).trace ≤ 1 := by rw [(map_trace_det ι M).1, hι_v]; exact hM_tr
  have hMw_det : Valued.v (M.map ι).det ≤ 1 := by rw [(map_trace_det ι M).2, hι_v]; exact hM_det
  set U_mat := (1 + ι (π ^ k) * x) • (1 : M2 (New.LocField w)) + (ι (π ^ k) * y) • M.map ι
  have hU_det : Valued.v U_mat.det = 1 := val_span_det_eq_one hMw_tr hMw_det
    (by rw [add_sub_cancel_left, Valuation.map_mul, hι_v]; exact mul_lt_one_of_lt_of_le (hπ_lt k hk) hx_val) (by rw [Valuation.map_mul, hι_v]; exact mul_lt_one_of_lt_of_le (hπ_lt k hk) hy_val)
  set u_k : GL (Fin 2) (New.LocField w) := Matrix.nonsingInvUnit U_mat (isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hU_det)
  set B_u := c_k • (1 : M2 (New.LocField u)) + r_k • M; set B_w := B_u.map ι
  have hBw_eq : B_w = ι c_k • (1 : M2 (New.LocField w)) + ι r_k • M.map ι := span_map ι M c_k r_k
  have hU_eq : U_mat = 1 + (e * ι (π ^ k)) • B_w := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [U_mat, B_w, B_u, x, y] <;> ring
  set f : ℕ → Polynomial (New.LocField w) := fun i ↦ 1 + Polynomial.C ((σ_loc ^ i) e * ι (π ^ k)) * Polynomial.X
  have hN_eval (n : ℕ) : (locTwistedNorm σ_loc n u_k).val = Polynomial.aeval B_w (∏ i ∈ Finset.range n, f i) := by
    induction n with | zero => simp [locTwistedNorm] | succ n ih =>
      rw [unram_locTwistedNorm_succ_right, Units.val_mul, ih, Finset.prod_range_succ, map_mul]; congr 1
      change U_mat.map (σ_loc ^ n) = Polynomial.aeval B_w (f n)
      rw [show U_mat.map (σ_loc ^ n) = 1 + ((σ_loc ^ n) e * ι (π ^ k)) • B_w by rw [hU_eq]; exact Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hBw_eq, hσ_pow_incl, apply_ite (σ_loc ^ n), map_one, map_zero, Matrix.one_apply],
        map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  set P := ∏ i ∈ Finset.range p, f i
  have hP_map : P.map σ_loc = P := by
    have hshift : P.map σ_loc = ∏ i ∈ Finset.range p, f (i + 1) := by
      dsimp [P]; rw [Polynomial.map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [f, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      congr 2; rw [map_mul, show σ_loc (ι (π ^ k)) = ι (π ^ k) from RingHom.congr_fun hσ_incl (π ^ k), show σ_loc ((σ_loc ^ i) e) = (σ_loc ^ (i + 1)) e from by rw [pow_succ', RingHom.coe_mul, Function.comp_apply]]
    have hfp : f p = f 0 := by simp only [f, show (σ_loc ^ p) e = e from by rw [hσ_pow]; rfl]; rfl
    rw [hshift]; apply mul_left_cancel₀ (fun h ↦ by have := congrArg (Polynomial.eval 0) h; simp [f] at this : f 0 ≠ 0)
    rw [mul_comm (f 0), ← Finset.prod_range_succ' f p, Finset.prod_range_succ f p, hfp, mul_comm]
  obtain ⟨hP0, hP1_raw, hPm⟩ := poly_prod_coeff_bounds hk (Finset.range p) (fun i ↦ (σ_loc ^ i) e * ι (π ^ k)) fun i _ ↦ by rw [Valuation.map_mul, hσ_v, hι_v, val_pi_pow]; exact mul_le_of_le_one_left' he_val
  have hP1 : P.coeff 1 = ι (π ^ k) := by rw [hP1_raw, ← Finset.sum_mul, he_tr, one_mul]
  choose q_u hq_u using fun m : ℕ ↦ (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix (P.coeff m)).mp (by rw [← Polynomial.coeff_map, hP_map])
  let q' (m : ℕ) := q_u m / π ^ (k + 1)
  have hq'_val (m : ℕ) (hm : 2 ≤ m) : Valued.v (q' m) ≤ 1 := by
    have hqm : Valued.v (q_u m) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by rw [← hι_v, hq_u m]; exact hPm m hm
    rw [show q' m = q_u m / π ^ (k + 1) from rfl, div_eq_mul_inv, Valuation.map_mul, map_inv₀, val_pi_pow, ← WithZero.exp_neg, neg_neg]
    exact (mul_le_mul_of_nonneg_right hqm zero_le).trans_eq (by rw [← WithZero.exp_add]; simp)
  set P_u : Polynomial (New.LocField u) := 1 + Polynomial.C (π ^ k) * Polynomial.X + Polynomial.C (π ^ (k + 1)) * ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), Polynomial.C (q' m) * Polynomial.X ^ m
  have hPu_map : P_u.map ι = P := by
    ext m; rw [Polynomial.coeff_map]; rcases m with _ | _ | m
    · simp only [P_u, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]; simp [show P.coeff 0 = 1 from hP0]
    · simp only [P_u, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]; simp [show P.coeff 1 = ι (π ^ k) from hP1]
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]
      simp only [Finset.mem_Ico, show ¬ (m + 2 = 0) by omega, show ¬ (m + 2 = 1) by omega, ↓reduceIte, add_zero, zero_add, show 2 ≤ m + 2 by omega, true_and]
      split_ifs with hm
      · rw [show π ^ (k + 1) * q' (m + 1 + 1) = q_u (m + 1 + 1) by dsimp [q']; field_simp [pow_ne_zero (k + 1) hπ_ne], hq_u]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 2), mul_zero, map_zero]
  have hNu_eq : (locTwistedNorm σ_loc p u_k).val = (Polynomial.aeval B_u P_u).map ι := by rw [hN_eval p, show (∏ i ∈ Finset.range p, f i) = P from rfl, ← hPu_map]; exact aeval_map_mat ι B_u P_u
  set R_u := ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), q' m • B_u ^ m
  have hRu_span : ∃ α_R β_R : New.LocField u, Valued.v α_R ≤ 1 ∧ Valued.v β_R ≤ 1 ∧ R_u = α_R • (1 : M2 (New.LocField u)) + β_R • M := by
    classical
    suffices h : ∀ s : Finset ℕ, (∀ m ∈ s, 2 ≤ m) → ∃ α β : New.LocField u, Valued.v α ≤ 1 ∧ Valued.v β ≤ 1 ∧ (∑ m ∈ s, q' m • B_u ^ m) = α • (1 : M2 (New.LocField u)) + β • M from h _ (fun _ hm ↦ (Finset.mem_Ico.mp hm).1)
    intro s hs; induction s using Finset.induction with | empty => exact ⟨0, 0, by simp, by simp, by simp⟩ | @insert m s hm ih =>
      obtain ⟨α, β, hα, hβ, hsum⟩ := ih (fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)); obtain ⟨am, bm, ham, hbm, hBm⟩ := span_pow_mem_int hM_tr hM_det hc_k hr_k m; have hqm := hq'_val m (hs m (Finset.mem_insert_self m s))
      exact ⟨q' m * am + α, q' m * bm + β, val_add_le_one (val_mul_le_one hqm ham) hα, val_add_le_one (val_mul_le_one hqm hbm) hβ, by rw [Finset.sum_insert hm, hsum, hBm, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel⟩
  obtain ⟨α_R, β_R, hαR, hβR, hRu_eq⟩ := hRu_span
  set N_0 := Polynomial.aeval B_u P_u; set T_k := (1 + π ^ k * c_k) • (1 : M2 (New.LocField u)) + (π ^ k * r_k) • M
  have hN0_eq : N_0 = T_k + π ^ (k + 1) • R_u := by
    simp only [N_0, P_u, R_u, map_add, map_one, map_mul, map_sum, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]
    rw [show T_k = 1 + π ^ k • B_u by simp [T_k, B_u, smul_add, smul_smul, add_smul, add_assoc]]
  set a₀ := 1 + π ^ k * c_k + π ^ (k + 1) * α_R; set b₀ := π ^ k * r_k + π ^ (k + 1) * β_R
  have hN0_span : N_0 = a₀ • (1 : M2 (New.LocField u)) + b₀ • M := by rw [hN0_eq, hRu_eq]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [T_k, a₀, b₀] <;> ring
  have ha0_lt : Valued.v (a₀ - 1) < 1 := by rw [show a₀ - 1 = π ^ k * c_k + π ^ (k + 1) * α_R by dsimp [a₀]; ring]; exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (hπ_lt k hk) hc_k) (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (hπ_lt (k + 1) (by omega)) hαR))
  have hb0_lt : Valued.v b₀ < 1 := (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (hπ_lt k hk) hr_k) (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (hπ_lt (k + 1) (by omega)) hβR))
  have hN0_det : Valued.v N_0.det = 1 := by rw [hN0_span]; exact val_span_det_eq_one hM_tr hM_det ha0_lt hb0_lt
  have ha0_val : Valued.v a₀ ≤ 1 := by rw [show a₀ = 1 + (a₀ - 1) by ring]; exact val_add_le_one (by simp) ha0_lt.le
  set adj := N_0.trace • (1 : M2 (New.LocField u)) - N_0
  have hadj_a : Valued.v (a₀ + b₀ * M.trace) ≤ 1 := val_add_le_one ha0_val (val_mul_le_one hb0_lt.le hM_tr); have hadj_b : Valued.v (-b₀) ≤ 1 := by rw [Valuation.map_neg]; exact hb0_lt.le
  set u₁ := (a₀ + b₀ * M.trace) * α_R - (-b₀) * β_R * M.det; set v₁ := (a₀ + b₀ * M.trace) * β_R + (-b₀) * α_R + (-b₀) * β_R * M.trace
  have hadjR : adj * R_u = u₁ • (1 : M2 (New.LocField u)) + v₁ • M := by
    have hadj_span : adj = (a₀ + b₀ * M.trace) • (1 : M2 (New.LocField u)) + (-b₀) • M := by rw [show adj = N_0.trace • 1 - N_0 from rfl, hN0_span]; exact Matrix.ext fun i j ↦ by simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply, Matrix.trace_fin_two]; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hadj_span, hRu_eq, span_mul]
  set c' := -(N_0.det)⁻¹ * u₁; set r' := -(N_0.det)⁻¹ * v₁; have hdet_inv : Valued.v (-(N_0.det)⁻¹) = 1 := by rw [Valuation.map_neg, map_inv₀, hN0_det, inv_one]
  set T_next := (1 + π ^ (k + 1) * c') • (1 : M2 (New.LocField u)) + (π ^ (k + 1) * r') • M
  have hmul_u : T_k = N_0 * T_next := by
    rw [show T_next = 1 - (π ^ (k + 1) * (N_0.det)⁻¹) • (adj * R_u) by rw [hadjR]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [T_next, c', r'] <;> ring, mul_sub, mul_one, mul_smul_comm, ← Matrix.mul_assoc]; dsimp only [adj]
    rw [cayley_hamilton_fin2, smul_mul_assoc, smul_smul, one_mul, show π ^ (k + 1) * (N_0.det)⁻¹ * N_0.det = π ^ (k + 1) by rw [mul_assoc, inv_mul_cancel₀ (fun h ↦ by simp [h] at hN0_det), mul_one], hN0_eq, add_sub_cancel_right]
  refine ⟨u_k, x, y, c', r', hx_val, hy_val, val_mul_le_one hdet_inv.le (val_sub_le_one (val_mul_le_one hadj_a hαR) (val_mul_le_one (val_mul_le_one hadj_b hβR) hM_det)),
    val_mul_le_one hdet_inv.le (val_add_le_one (val_add_le_one (val_mul_le_one hadj_a hβR) (val_mul_le_one hadj_b hαR)) (val_mul_le_one (val_mul_le_one hadj_b hβR) hM_tr)), rfl, ?_⟩
  have hmul_w := congrArg (Matrix.map · ι) hmul_u; rw [Matrix.map_mul, ← hNu_eq] at hmul_w; simpa [T_k, T_next, span_map] using hmul_w

/-- Principal norm lifting in `1 + π_u^d (𝓞_w · 1 + 𝓞_w · M_w)` (`d > 0`). -/
theorem elliptic_inert_norm_lift_principal {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (hM_reg : M.trace ^ 2 ≠ 4 * M.det)
    {d : ℕ} (hd : 0 < d) (c₀ r₀ : New.LocField u) (hc₀ : Valued.v c₀ ≤ 1) (hr₀ : Valued.v r₀ ≤ 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw; let π := (New.uniformizer u).val
    ∃ (β : GL (Fin 2) (New.LocField w)) (c r : New.LocField w), Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 ∧
      β.val = (1 + ι (π ^ d) * c) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι (π ^ d) * r) • M.map ι ∧
      (locTwistedNorm σ_loc p β).val = (1 + ι (π ^ d * c₀)) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + ι (π ^ d * r₀) • M.map ι := by
  set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw; set π := (New.uniformizer u).val; set M_w := M.map ι
  have hι_v := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  have hMw_fix : M_w.map σ_loc = M_w := Matrix.ext fun i j ↦ RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (M i j)
  have hMw_tr : Valued.v M_w.trace ≤ 1 := by rw [(map_trace_det ι M).1, hι_v]; exact hM_tr
  have hMw_det : Valued.v M_w.det ≤ 1 := by rw [(map_trace_det ι M).2, hι_v]; exact hM_det
  have hπ_pow_v (n : ℕ) : Valued.v (ι (π ^ n)) = WithZero.exp (-(n : ℤ)) := by rw [hι_v, val_pi_pow]
  have hπd_le : Valued.v (ι (π ^ d)) ≤ 1 := by rw [hπ_pow_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  let T (k : ℕ) (c r : New.LocField u) := (1 + ι (π ^ k * c)) • (1 : M2 (New.LocField w)) + ι (π ^ k * r) • M_w
  let State (n : ℕ) := { s : GL (Fin 2) (New.LocField w) × New.LocField w × New.LocField w × New.LocField u × New.LocField u //
    Valued.v s.2.1 ≤ 1 ∧ Valued.v s.2.2.1 ≤ 1 ∧ s.1.val = (1 + ι (π ^ d) * s.2.1) • (1 : M2 (New.LocField w)) + (ι (π ^ d) * s.2.2.1) • M_w ∧
    Valued.v s.2.2.2.1 ≤ 1 ∧ Valued.v s.2.2.2.2 ≤ 1 ∧ (locTwistedNorm σ_loc p s.1).val * T (d + n) s.2.2.2.1 s.2.2.2.2 = T d c₀ r₀ }
  let init : State 0 := ⟨(1, 0, 0, c₀, r₀), by simp, by simp, by simp, hc₀, hr₀, by
    have h1 (m : ℕ) : locTwistedNorm σ_loc m (1 : GL (Fin 2) (New.LocField w)) = 1 := by induction m with | zero => rfl | succ m ih => simp [locTwistedNorm, ih]
    simp [h1 p, T]⟩
  let step (n : ℕ) (s : State n) : { s' : State (n + 1) // Valued.v (s'.1.2.1 - s.1.2.1) ≤ WithZero.exp (-(n : ℤ)) ∧ Valued.v (s'.1.2.2.1 - s.1.2.2.1) ≤ WithZero.exp (-(n : ℤ)) } := by
    rcases s with ⟨⟨β, bc, br, c, r⟩, hbc, hbr, hβ, hc, hr, hnorm⟩
    have hstep := elliptic_inert_principal_norm_step hw hp hdeg hw_inert σ hσ_ord hw_fix M hM_tr hM_det hM_reg (by omega : 1 ≤ d + n) c r hc hr
    let u_n := hstep.choose; let x := hstep.choose_spec.choose; let y := hstep.choose_spec.choose_spec.choose
    let c' := hstep.choose_spec.choose_spec.choose_spec.choose; let r' := hstep.choose_spec.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hx, hy, hc', hr', hu_eq, hT_eq⟩ := hstep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let dc := (1 + ι (π ^ d) * bc) * x - ι (π ^ d) * br * y * ι M.det; let dr := (1 + ι (π ^ d) * bc) * y + ι (π ^ d) * br * x + ι (π ^ d) * br * y * ι M.trace
    have h1bc : Valued.v (1 + ι (π ^ d) * bc) ≤ 1 := val_add_le_one (by simp) (val_mul_le_one hπd_le hbc)
    have hdc_v : Valued.v dc ≤ 1 := val_sub_le_one (val_mul_le_one h1bc hx) (val_mul_le_one (val_mul_le_one (val_mul_le_one hπd_le hbr) hy) (by rw [hι_v]; exact hM_det))
    have hdr_v : Valued.v dr ≤ 1 := val_add_le_one (val_add_le_one (val_mul_le_one h1bc hy) (val_mul_le_one (val_mul_le_one hπd_le hbr) hx)) (val_mul_le_one (val_mul_le_one (val_mul_le_one hπd_le hbr) hy) (by rw [hι_v]; exact hM_tr))
    let bc' := bc + ι (π ^ n) * dc; let br' := br + ι (π ^ n) * dr
    have hπn_le : Valued.v (ι (π ^ n)) ≤ 1 := by rw [hπ_pow_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hu_eq' : u_n.val = (1 + ι (π ^ d) * ι (π ^ n) * x) • (1 : M2 (New.LocField w)) + (ι (π ^ d) * ι (π ^ n) * y) • M_w :=
      hu_eq.trans (congrArg (fun z ↦ (1 + z * x) • (1 : M2 (New.LocField w)) + (z * y) • M_w) (by rw [pow_add, map_mul] : ι (π ^ (d + n)) = ι (π ^ d) * ι (π ^ n)))
    have hβ' : (β * u_n).val = (1 + ι (π ^ d) * bc') • (1 : M2 (New.LocField w)) + (ι (π ^ d) * br') • M_w := by
      rw [Units.val_mul, hβ, hu_eq', span_mul, show M_w.det = ι M.det from (map_trace_det ι M).2, show M_w.trace = ι M.trace from (map_trace_det ι M).1]
      exact Matrix.ext fun i j ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; dsimp only [bc', br', dc, dr]; ring
    have hT_eq' : T (d + n) c r = (locTwistedNorm σ_loc p u_n).val * T (d + (n + 1)) c' r' := by dsimp only [T, M_w]; rw [← Nat.add_assoc]; exact hT_eq
    exact ⟨⟨(β * u_n, bc', br', c', r'), val_add_le_one hbc (val_mul_le_one hπn_le hdc_v), val_add_le_one hbr (val_mul_le_one hπn_le hdr_v),
      hβ', hc', hr', by rw [locTwistedNorm_mul_of_span σ_loc M_w hMw_fix p β u_n ⟨_, _, hβ⟩ ⟨_, _, hu_eq⟩, Units.val_mul, Matrix.mul_assoc, ← hT_eq', hnorm]⟩,
      by rw [show bc' - bc = ι (π ^ n) * dc by dsimp [bc']; ring, Valuation.map_mul, hπ_pow_v]; exact mul_le_of_le_one_right' hdc_v,
      by rw [show br' - br = ι (π ^ n) * dr by dsimp [br']; ring, Valuation.map_mul, hπ_pow_v]; exact mul_le_of_le_one_right' hdr_v⟩
  let S : ∀ n : ℕ, State n := Nat.rec init (fun n s ↦ (step n s).1); have hq_inv_lt : (w.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast w.one_lt_q)
  let bc_seq (n : ℕ) := (S n).1.2.1; let br_seq (n : ℕ) := (S n).1.2.2.1
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete <| (cauchySeq_of_le_geometric (w.q : ℝ)⁻¹ 1 hq_inv_lt fun n ↦ by rw [one_mul, dist_eq_norm, ← norm_neg, neg_sub]; exact norm_le_inv_pow n _ (step n (S n)).2.1 : CauchySeq bc_seq)
  obtain ⟨r, hr_lim⟩ := cauchySeq_tendsto_of_complete <| (cauchySeq_of_le_geometric (w.q : ℝ)⁻¹ 1 hq_inv_lt fun n ↦ by rw [one_mul, dist_eq_norm, ← norm_neg, neg_sub]; exact norm_le_inv_pow n _ (step n (S n)).2.2 : CauchySeq br_seq)
  have h_val_lim (z : New.LocField w) (f : ℕ → New.LocField w) (hf : Filter.Tendsto f Filter.atTop (nhds z)) (hb : ∀ n, Valued.v (f n) ≤ 1) : Valued.v z ≤ 1 := by
    have hball := Metric.isClosed_closedBall.mem_of_tendsto hf (Filter.Eventually.of_forall fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right, norm_le_one_iff_v]; exact hb n)
    rwa [Metric.mem_closedBall, dist_zero_right, norm_le_one_iff_v] at hball
  have hc_val := h_val_lim c bc_seq hc_lim (fun n ↦ (S n).2.1); have hr_val := h_val_lim r br_seq hr_lim (fun n ↦ (S n).2.2.1)
  have hπd_lt : Valued.v (ι (π ^ d)) < 1 := by rw [hπ_pow_v, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  set β_mat := (1 + ι (π ^ d) * c) • (1 : M2 (New.LocField w)) + (ι (π ^ d) * r) • M_w
  have hβ_det : Valued.v β_mat.det = 1 := val_span_det_eq_one hMw_tr hMw_det (by rw [add_sub_cancel_left, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hπd_lt hc_val) (by rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hπd_lt hr_val)
  set β : GL (Fin 2) (New.LocField w) := Matrix.nonsingInvUnit β_mat (isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hβ_det)
  have hβ_lim (i j : Fin 2) : Filter.Tendsto (fun n ↦ (S n).1.1.val i j) Filter.atTop (nhds (β.val i j)) := by
    simp_rw [fun n ↦ show (S n).1.1.val i j = (1 + ι (π ^ d) * bc_seq n) * (1 : M2 (New.LocField w)) i j + (ι (π ^ d) * br_seq n) * M_w i j by dsimp [bc_seq, br_seq]; rw [(S n).2.2.2.1]; simp]
    rw [show β.val i j = (1 + ι (π ^ d) * c) * (1 : M2 (New.LocField w)) i j + (ι (π ^ d) * r) * M_w i j by simp [show β.val = β_mat from rfl, β_mat]]
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hc_lim)).mul tendsto_const_nhds).add ((tendsto_const_nhds.mul hr_lim).mul tendsto_const_nhds)
  have hσ_cont (m : ℕ) : Continuous (⇑(σ_loc ^ m)) := by induction m with | zero => exact continuous_id | succ k ihc => rw [pow_succ']; exact (New.continuous_locMap σ.toRingHom hw_fix).comp ihc
  have hN_lim : ∀ i j : Fin 2, Filter.Tendsto (fun n ↦ (locTwistedNorm σ_loc p (S n).1.1).val i j) Filter.atTop (nhds ((locTwistedNorm σ_loc p β).val i j)) := by
    suffices h : ∀ m i j, Filter.Tendsto (fun n ↦ (locTwistedNorm σ_loc m (S n).1.1).val i j) Filter.atTop (nhds ((locTwistedNorm σ_loc m β).val i j)) from h p
    intro m; induction m with | zero => intro i j; simp [locTwistedNorm] | succ m ih =>
      intro i j; simp only [unram_locTwistedNorm_succ_right, Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, Fin.sum_univ_two]
      exact ((ih i 0).mul ((hσ_cont m).continuousAt.tendsto.comp (hβ_lim 0 j))).add ((ih i 1).mul ((hσ_cont m).continuousAt.tendsto.comp (hβ_lim 1 j)))
  have hT_lim (i j : Fin 2) : Filter.Tendsto (fun n ↦ T (d + n) (S n).1.2.2.2.1 (S n).1.2.2.2.2 i j) Filter.atTop (nhds ((1 : M2 (New.LocField w)) i j)) := by
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ ((w.q : ℝ)⁻¹) ^ (d + n)) Filter.atTop (nhds 0) := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity)) hq_inv_lt).comp (Filter.tendsto_add_atTop_nat d)).congr (fun n ↦ by simp [add_comm])
    have h_zero (s : ℕ → New.LocField u) (hs : ∀ n, Valued.v (s n) ≤ 1) : Filter.Tendsto (fun n ↦ ι (π ^ (d + n) * s n)) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_le_inv_pow (d + n) _ (by rw [hι_v, Valuation.map_mul, val_pi_pow]; exact mul_le_of_le_one_right' (hs n))) hpow0
    simpa [T] using show Filter.Tendsto (fun n ↦ T (d + n) (S n).1.2.2.2.1 (S n).1.2.2.2.2 i j) Filter.atTop (nhds ((1 + 0) * (1 : M2 (New.LocField w)) i j + 0 * M_w i j)) by
      simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact ((tendsto_const_nhds.add (h_zero _ fun n ↦ (S n).2.2.2.2.1)).mul tendsto_const_nhds).add ((h_zero _ fun n ↦ (S n).2.2.2.2.2.1).mul tendsto_const_nhds)
  refine ⟨β, c, r, hc_val, hr_val, rfl, Matrix.ext fun i j ↦ ?_⟩
  have hprod_lim : Filter.Tendsto (fun n ↦ ((locTwistedNorm σ_loc p (S n).1.1).val * T (d + n) (S n).1.2.2.2.1 (S n).1.2.2.2.2) i j) Filter.atTop (nhds (((locTwistedNorm σ_loc p β).val * (1 : M2 (New.LocField w))) i j)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; exact ((hN_lim i 0).mul (hT_lim 0 j)).add ((hN_lim i 1).mul (hT_lim 1 j))
  have hconst_lim : Filter.Tendsto (fun n ↦ ((locTwistedNorm σ_loc p (S n).1.1).val * T (d + n) (S n).1.2.2.2.1 (S n).1.2.2.2.2) i j) Filter.atTop (nhds (T d c₀ r₀ i j)) := by simp_rw [fun n ↦ (S n).2.2.2.2.2.2]; exact tendsto_const_nhds
  simpa [T, M_w] using tendsto_nhds_unique hprod_lim hconst_lim

/-- Hilbert 90 inside the elliptic subalgebra `L_w · 1 + L_w · M_w`. -/
theorem elliptic_inert_hilbert90_span {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hMw_ellip : ∀ μ : New.LocField w,
      μ ^ 2 - (M.map (New.locMap (algebraMap F L) hw)).trace * μ + (M.map (New.locMap (algebraMap F L) hw)).det ≠ 0)
    (δ₁ δ₀ : GL (Fin 2) (New.LocField w))
    (hδ₁ : ∃ c₁ r₁ : New.LocField w, δ₁.val = c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₁ • M.map (New.locMap (algebraMap F L) hw))
    (hδ₀ : ∃ c₀ r₀ : New.LocField w, δ₀.val = c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₀ • M.map (New.locMap (algebraMap F L) hw))
    (hN : locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ₁ = locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ₀) :
    ∃ t : GL (Fin 2) (New.LocField w), t⁻¹ * δ₁ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) t = δ₀ := by
  set σ_loc := New.locMap σ.toRingHom hw_fix; set ι := New.locMap (algebraMap F L) hw; set M_w := M.map ι
  have hMw_fix : M_w.map σ_loc = M_w := Matrix.ext fun i j ↦ RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (M i j)
  have hσ_pow : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have h_det_zero (a b : New.LocField w) (hdet : (a • (1 : M2 (New.LocField w)) + b • M_w).det = 0) : a • (1 : M2 (New.LocField w)) + b • M_w = 0 := by
    rw [span_det] at hdet; by_cases hb : b = 0
    · simp [show a = 0 by simpa [hb] using hdet, hb]
    · exfalso; refine hMw_ellip (-a / b) ((mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb))
      rw [show b ^ 2 * ((-a / b) ^ 2 - M_w.trace * (-a / b) + M_w.det) = a ^ 2 + a * b * M_w.trace + b ^ 2 * M_w.det by field_simp [hb]; ring]; exact hdet
  set u_gl := δ₁ * δ₀⁻¹
  have hu_span : ∃ a b : New.LocField w, u_gl.val = a • (1 : M2 (New.LocField w)) + b • M_w := by obtain ⟨c₁, r₁, h₁⟩ := hδ₁; obtain ⟨c₀', r₀', h₀'⟩ := span_inv_mem M_w δ₀ hδ₀; rw [show u_gl.val = δ₁.val * (δ₀⁻¹).val from rfl, h₁, h₀', span_mul]; exact ⟨_, _, rfl⟩
  have hu_N : locTwistedNorm σ_loc p u_gl = 1 := mul_right_cancel <| by rw [← locTwistedNorm_mul_of_span σ_loc M_w hMw_fix p u_gl δ₀ hu_span hδ₀, show u_gl * δ₀ = δ₁ by simp [u_gl], hN, one_mul]
  let T (z : New.LocField w) := ∑ i ∈ Finset.range p, ((σ_loc ^ i) z) • (locTwistedNorm σ_loc i u_gl).val
  have hT_span (z : New.LocField w) : ∃ a b : New.LocField w, T z = a • (1 : M2 (New.LocField w)) + b • M_w := by
    choose ca cb hcab using fun i : ℕ ↦ locTwistedNorm_mem_span σ_loc M_w hMw_fix i u_gl hu_span
    refine ⟨∑ i ∈ Finset.range p, (σ_loc ^ i) z * ca i, ∑ i ∈ Finset.range p, (σ_loc ^ i) z * cb i, ?_⟩; simp_rw [T, hcab, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  have hT_eq (z : New.LocField w) : u_gl.val * (T z).map σ_loc = T z := by
    have h1 : u_gl.val * (T z).map σ_loc = ∑ i ∈ Finset.range p, ((σ_loc ^ (i + 1)) z) • (locTwistedNorm σ_loc (i + 1) u_gl).val := by
      have hmap : (T z).map σ_loc = ∑ i ∈ Finset.range p, ((σ_loc ^ (i + 1)) z) • ((locTwistedNorm σ_loc i u_gl).val.map σ_loc) := by ext r c; simp only [T, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, pow_succ', RingHom.coe_mul, Function.comp_apply]
      rw [hmap, Matrix.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_smul, show u_gl.val * (locTwistedNorm σ_loc i u_gl).val.map σ_loc = (locTwistedNorm σ_loc (i + 1) u_gl).val from rfl]
    rw [h1]; refine add_right_cancel (b := ((σ_loc ^ 0) z) • (locTwistedNorm σ_loc 0 u_gl).val) ?_
    rw [← Finset.sum_range_succ' (fun i ↦ ((σ_loc ^ i) z) • (locTwistedNorm σ_loc i u_gl).val) p, Finset.sum_range_succ (fun i ↦ ((σ_loc ^ i) z) • (locTwistedNorm σ_loc i u_gl).val) p,
      show ((σ_loc ^ p) z) • (locTwistedNorm σ_loc p u_gl).val = ((σ_loc ^ 0) z) • (locTwistedNorm σ_loc 0 u_gl).val by simp [hσ_pow, hu_N, locTwistedNorm]]
  obtain ⟨z, hz⟩ : ∃ z : New.LocField w, T z ≠ 0 := by
    by_contra! hzero; have h00 := unram_sigma_linear_indep hw hp hdeg hw_inert σ hσ_ord hw_fix (fun i : Fin p ↦ (locTwistedNorm σ_loc i.1 u_gl).val 0 0) (fun x ↦ by
      have h := congrArg (fun m : M2 _ ↦ m 0 0) (hzero x); dsimp only [T] at h; rw [Fin.sum_univ_eq_sum_range (fun i ↦ (locTwistedNorm σ_loc i u_gl).val 0 0 * (σ_loc ^ i) x)]; simpa [mul_comm] using h) ⟨0, hp.pos⟩
    simp [locTwistedNorm] at h00
  obtain ⟨az, bz, hTz⟩ := hT_span z
  set t := Matrix.nonsingInvUnit (T z) (isUnit_iff_ne_zero.mpr fun h ↦ hz (by rw [hTz]; exact h_det_zero az bz (by rwa [← hTz])))
  have ht_eq : u_gl * Matrix.GeneralLinearGroup.map σ_loc t = t := Units.ext (hT_eq z)
  have hcomm : δ₀ * Matrix.GeneralLinearGroup.map σ_loc t = Matrix.GeneralLinearGroup.map σ_loc t * δ₀ := Units.ext <| by
    obtain ⟨c₀, r₀, h₀⟩ := hδ₀; rw [Units.val_mul, Units.val_mul, h₀, Matrix.GeneralLinearGroup.val_map_apply, show t.val = T z from rfl, hTz, span_map, hMw_fix, span_comm]
  refine ⟨t, ?_⟩
  calc t⁻¹ * δ₁ * Matrix.GeneralLinearGroup.map σ_loc t = t⁻¹ * u_gl * (δ₀ * Matrix.GeneralLinearGroup.map σ_loc t) := by simp [u_gl, mul_assoc]
    _ = t⁻¹ * (u_gl * Matrix.GeneralLinearGroup.map σ_loc t) * δ₀ := by rw [hcomm]; group
    _ = δ₀ := by rw [ht_eq, inv_mul_cancel, one_mul]

end UnramEllipticInertAux

end Lib.HilbertGalois.BaseChange
