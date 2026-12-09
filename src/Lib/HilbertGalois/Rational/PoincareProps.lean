module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.BesselIntegralProps
import Mathlib.Algebra.Order.Star.Int
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Convergence, `Γ₀(N)`-automorphy, and Fourier-coefficient bounds for Poincaré series

* `summable_norm_poincareTerm`: absolute convergence of `P_{n, N, χ}(τ)` on `ℍ` (`k ≥ 3`).
* `poincareSeries_slash_gamma0`: weight-`k` `Γ₀(N)`-automorphy with nebentypus `χ` (`Odd k`,
  `χ(-1) = -1`).
* `summable_norm_poincareFourierCoeff`: absolute convergence of the Kloosterman–Bessel series
  defining `poincareFourierCoeff k N χ n m` (using trivial `‖K‖ ≤ c` and `norm_besselIntegral_le`).
* `norm_poincareFourierCoeff_le`: polynomial growth bound `O(m^{k - 1})`.
* `conj_poincareFourierCoeff`: `conj(poincareFourierCoeff k N χ⁻¹ n m) = poincareFourierCoeff k N χ n m`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane
open scoped Matrix MatrixGroups

namespace Lib.HilbertGalois.Rational

private lemma norm_dirichletChar_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  have hpow : (χ a) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← ha.unit_spec, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hpow, norm_one])

private lemma norm_dirichletChar_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (a : ZMod N) : ‖χ a‖ ≤ 1 :=
  if hu : IsUnit a then (norm_dirichletChar_eq_one χ hu).le else by rw [MulChar.map_nonunit χ hu, norm_zero]; exact zero_le_one

private lemma conj_dirichletChar_mul_self {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : starRingEnd ℂ (χ a) * χ a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dirichletChar_eq_one χ ha, one_pow, ofReal_one]

/-- Absolute convergence of the Poincaré series `P_{n, N, χ}(τ)` for `3 ≤ k`, `1 ≤ N`, `1 ≤ n`. -/
theorem summable_norm_poincareTerm {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) (τ : UpperHalfPlane) :
    Summable fun p : PoincareRow N ↦ ‖poincareTerm k N (⇑χ) n p τ‖ := by
  have _ := hn; have : NeZero N := ⟨by omega⟩
  have hinj : Function.Injective (fun p : PoincareRow N ↦ (![(p.1.1 : ℤ), p.1.2] : Fin 2 → ℤ)) :=
    fun _ _ h ↦ Subtype.ext (Prod.ext (Int.ofNat.inj (congrFun h 0)) (congrFun h 1))
  refine (((EisensteinSeries.summable_one_div_norm_rpow (k := (k : ℝ))
    (by exact_mod_cast (by omega : 2 < k))).comp_injective hinj).mul_left
    ((EisensteinSeries.r τ) ^ (-(k : ℝ)))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  unfold poincareTerm; rw [norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_exp]
  have h1 := norm_dirichletChar_le_one χ (p.1.2 : ZMod N)
  have h2 : Real.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)).re ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    rw [show (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ)).re =
        -(2 * Real.pi * (n : ℝ) * (poincareMatrix p • τ).im) by simp [Complex.mul_re, Complex.mul_im]]
    exact neg_nonpos.mpr (by have hz := (poincareMatrix p • τ).im_pos; positivity)
  have h3 : ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) ≤
      (EisensteinSeries.r τ) ^ (-(k : ℝ)) * ‖![(p.1.1 : ℤ), p.1.2]‖ ^ (-(k : ℝ)) := by
    rw [show ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) =
        ‖((![(p.1.1 : ℤ), p.1.2] 0 : ℤ) : ℂ) * (τ : ℂ) + (![(p.1.1 : ℤ), p.1.2] 1 : ℤ)‖ ^ (-(k : ℝ)) by
      rw [← Real.rpow_intCast]; simp]
    exact EisensteinSeries.summand_bound τ (by positivity) ![(p.1.1 : ℤ), p.1.2]
  calc _ ≤ 1 * ‖(p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)‖ ^ (-(k : ℤ)) * 1 := by gcongr
    _ ≤ _ := by simpa only [one_mul, mul_one, Function.comp_apply] using h3

private lemma poincareMatrix_bottom {N : ℕ} (p : PoincareRow N) :
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1.1 : ℤ)) ∧
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2) := by
  by_cases h : p.1.1 = 0
  · have hp := p.2.resolve_right (fun _ ↦ by omega); simp [poincareMatrix, h, hp.2]
  · simp [poincareMatrix, h]

private lemma poincareRow_dvd {N : ℕ} (p : PoincareRow N) : (N : ℤ) ∣ (p.1.1 : ℤ) :=
  p.2.elim (fun h ↦ by simp [h.1]) (fun h ↦ Int.natCast_dvd_natCast.mpr h.2.1)

private lemma isCoprime_bottom_row (g : SL(2, ℤ)) :
    IsCoprime ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by
  refine ⟨-((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1), (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0, ?_⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe g; rw [Matrix.det_fin_two] at hdet; linarith

private lemma poincareRow_mul_dvd {N : ℕ} (p : PoincareRow N) (γ : SL(2, ℤ))
    (hγ : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    (N : ℤ) ∣ ((poincareMatrix p * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (poincareMatrix_bottom p).1]
  exact dvd_add (dvd_mul_of_dvd_left (poincareRow_dvd p) _) (dvd_mul_of_dvd_right hγ _)

private lemma exp_two_pi_i_nat_sl_eq_of_bottom_eq {g₁ g₂ : SL(2, ℤ)}
    (h10 : g₁ 1 0 = g₂ 1 0) (h11 : g₁ 1 1 = g₂ 1 1) (n : ℕ) (τ : UpperHalfPlane) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((g₁ • τ : UpperHalfPlane) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((g₂ • τ : UpperHalfPlane) : ℂ)) := by
  set a₁ := g₁ 0 0; set b₁ := g₁ 0 1; set a₂ := g₂ 0 0; set b₂ := g₂ 0 1; set c := g₂ 1 0; set d := g₂ 1 1
  have hd₁ : a₁ * d - b₁ * c = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe g₁; rw [Matrix.det_fin_two, h10, h11] at this; exact this
  have hd₂ : a₂ * d - b₂ * c = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe g₂; rw [Matrix.det_fin_two] at this; exact this
  set m : ℤ := b₁ * a₂ - a₁ * b₂
  have hmc : a₁ - a₂ = m * c := by
    calc a₁ - a₂ = a₁ * (a₂ * d - b₂ * c) - a₂ * (a₁ * d - b₁ * c) := by rw [hd₁, hd₂]; ring
      _ = m * c := by dsimp [m]; ring
  have hmd : b₁ - b₂ = m * d := by
    calc b₁ - b₂ = b₁ * (a₂ * d - b₂ * c) - b₂ * (a₁ * d - b₁ * c) := by rw [hd₁, hd₂]; ring
      _ = m * d := by dsimp [m]; ring
  have hden : ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g₂) τ
  have hdiff : ((g₁ • τ : UpperHalfPlane) : ℂ) = ((g₂ • τ : UpperHalfPlane) : ℂ) + (m : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [eq_intCast, Complex.ofReal_intCast, h10, h11]; rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
    have hmc' : (a₁ : ℂ) - (a₂ : ℂ) = (m : ℂ) * (c : ℂ) := by exact_mod_cast hmc
    have hmd' : (b₁ : ℂ) - (b₂ : ℂ) = (m : ℂ) * (d : ℂ) := by exact_mod_cast hmd
    linear_combination hmc' * (τ : ℂ) + hmd'
  rw [hdiff, mul_add, Complex.exp_add, show 2 * Real.pi * Complex.I * (n : ℂ) * (m : ℂ) =
      ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma dvd_toNat {N : ℕ} {c : ℤ} (hc : (N : ℤ) ∣ c) (h0 : 0 ≤ c) : N ∣ c.toNat :=
  Int.natCast_dvd.mp (show (N : ℤ) ∣ (c.toNat : ℤ) from (Int.toNat_of_nonneg h0).symm ▸ hc)

private def normalizeRow (N : ℕ) (c d : ℤ) (hc : (N : ℤ) ∣ c) (hcop : IsCoprime c d) : PoincareRow N :=
  if hpos : 0 < c then
    ⟨(c.toNat, d), Or.inr ⟨by omega, dvd_toNat hc hpos.le, by rwa [Int.toNat_of_nonneg hpos.le]⟩⟩
  else if hneg : c < 0 then
    ⟨((-c).toNat, -d), Or.inr ⟨by omega, dvd_toNat hc.neg_right (by omega),
      by rw [Int.toNat_of_nonneg (by omega)]; exact hcop.neg_left.neg_right⟩⟩
  else ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩

private def normSign (c d : ℤ) : ℤ := if 0 < c then 1 else if c < 0 then -1 else if d = 1 then 1 else -1

private lemma normalizeRow_eq_mul_normSign {N : ℕ} (c d : ℤ) (hc : (N : ℤ) ∣ c) (hcop : IsCoprime c d) :
    ((normalizeRow N c d hc hcop).1.1 : ℤ) = normSign c d * c ∧ (normalizeRow N c d hc hcop).1.2 = normSign c d * d := by
  unfold normalizeRow normSign; split_ifs with hpos hneg hd1
  · simp [Int.toNat_of_nonneg hpos.le]
  · simp [Int.toNat_of_nonneg (by omega : 0 ≤ -c)]
  · simp [show c = 0 by omega, hd1]
  · have hc0 : c = 0 := (by omega); rcases hcop with ⟨x, y, hxy⟩; simp [hc0] at hxy
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact absurd rfl hd1; simp [hc0]]

private lemma normalizeRow_neg {N : ℕ} (c d : ℤ) (hc : (N : ℤ) ∣ c) (hcop : IsCoprime c d) :
    normalizeRow N (-c) (-d) hc.neg_right hcop.neg_left.neg_right = normalizeRow N c d hc hcop := by
  unfold normalizeRow; split_ifs <;> first | omega | rfl | exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma normalizeRow_self {N : ℕ} (p : PoincareRow N) :
    normalizeRow N (p.1.1 : ℤ) p.1.2 (poincareRow_dvd p)
      (p.2.elim (fun ⟨h0, h1⟩ ↦ by simp [h0, h1, isCoprime_zero_left]) fun h ↦ h.2.2) = p := by
  unfold normalizeRow; split_ifs with hpos hneg
  · exact Subtype.ext (Prod.ext rfl rfl)
  · omega
  · have hp := p.2.resolve_right (fun _ ↦ by omega); exact Subtype.ext (Prod.ext hp.1.symm hp.2.symm)

private def actRow {N : ℕ} (γ : SL(2, ℤ)) (hγ : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (p : PoincareRow N) : PoincareRow N :=
  normalizeRow N ((poincareMatrix p * γ : SL(2, ℤ)) 1 0) ((poincareMatrix p * γ : SL(2, ℤ)) 1 1)
    (poincareRow_mul_dvd p γ hγ) (isCoprime_bottom_row _)

private lemma actRow_inv_actRow {N : ℕ} (γ : SL(2, ℤ)) (hγ : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (hγ' : (N : ℤ) ∣ (γ⁻¹ : SL(2, ℤ)) 1 0) (p : PoincareRow N) : actRow γ⁻¹ hγ' (actRow γ hγ p) = p := by
  set M := poincareMatrix p * γ; set q := actRow γ hγ p; set ε := normSign (M 1 0) (M 1 1)
  have hnorm : (q.1.1 : ℤ) = ε * M 1 0 ∧ q.1.2 = ε * M 1 1 :=
    normalizeRow_eq_mul_normSign (M 1 0) (M 1 1) (poincareRow_mul_dvd p γ hγ) (isCoprime_bottom_row _)
  have hmul : ∀ j : Fin 2, (poincareMatrix q * γ⁻¹ : SL(2, ℤ)) 1 j =
      ε * (poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 j := fun j ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      (poincareMatrix_bottom q).1, (poincareMatrix_bottom q).2, hnorm.1, hnorm.2]
    have hMγ := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 j) (show M * γ⁻¹ = poincareMatrix p by simp [M])
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hMγ; linear_combination ε * hMγ
  have hmul0 : (poincareMatrix q * γ⁻¹ : SL(2, ℤ)) 1 0 = ε * (p.1.1 : ℤ) := by simpa [(poincareMatrix_bottom p).1] using hmul 0
  have hmul1 : (poincareMatrix q * γ⁻¹ : SL(2, ℤ)) 1 1 = ε * p.1.2 := by simpa [(poincareMatrix_bottom p).2] using hmul 1
  change actRow γ⁻¹ hγ' q = p; unfold actRow; simp_rw [hmul0, hmul1]
  rcases (by dsimp [ε, normSign]; split_ifs <;> simp : ε = 1 ∨ ε = -1) with h1 | h1
  · simp only [h1, one_mul]; exact normalizeRow_self p
  · simp only [h1, neg_one_mul]; rw [normalizeRow_neg]; exact normalizeRow_self p

/-- Weight-`k` `Γ₀(N)`-automorphy of `poincareSeries k N χ n` with character `χ` (`Odd k`, `χ(-1) = -1`). -/
theorem poincareSeries_slash_gamma0 {k N : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) (hodd : χ (-1 : ZMod N) = -1)
    {n : ℕ} (hn : 1 ≤ n) (γ : SL(2, ℤ))
    (hγ : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (τ : UpperHalfPlane) :
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
      poincareSeries k N (⇑χ) n (γ • τ) =
      χ (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) *
        poincareSeries k N (⇑χ) n τ := by
  have : NeZero N := ⟨by omega⟩
  have hγinv : (N : ℤ) ∣ ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rw [show ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      by simp [Matrix.SpecialLinearGroup.SL2_inv_expl]]; exact hγ.neg_right
  let e : PoincareRow N ≃ PoincareRow N :=
    { toFun := actRow γ hγ, invFun := actRow γ⁻¹ hγinv, left_inv := actRow_inv_actRow γ hγ hγinv,
      right_inv := fun p ↦ by simpa using actRow_inv_actRow γ⁻¹ hγinv (by simpa using hγ) p }
  have hsum_τ := (summable_norm_poincareTerm hk3 hN χ hn τ).of_norm
  have hsum_gτ := (summable_norm_poincareTerm hk3 hN χ hn (γ • τ)).of_norm
  have hunit_dγ : IsUnit ((γ 1 1 : ℤ) : ZMod N) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    have hdet := Matrix.SpecialLinearGroup.det_coe γ; rw [Matrix.det_fin_two] at hdet
    obtain ⟨m, hm⟩ := hγ; refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩; linear_combination hdet + γ 0 1 * hm
  have hden_γ : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hterm : ∀ p : PoincareRow N,
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (γ • τ) =
        χ ((γ 1 1 : ℤ) : ZMod N) * poincareTerm k N (⇑χ) n (e p) τ := by
    intro p; set M := poincareMatrix p * γ; set q := e p; set ε := normSign (M 1 0) (M 1 1)
    have hnorm : (q.1.1 : ℤ) = ε * M 1 0 ∧ q.1.2 = ε * M 1 1 :=
    normalizeRow_eq_mul_normSign (M 1 0) (M 1 1) (poincareRow_mul_dvd p γ hγ) (isCoprime_bottom_row _)
    have hε : ε = 1 ∨ ε = -1 := by dsimp [ε, normSign]; split_ifs <;> simp
    have hε_sq : ε * ε = 1 := by rcases hε with h1 | h1 <;> simp [h1]
    have hM0 : M 1 0 = ε * (q.1.1 : ℤ) := by rw [hnorm.1, ← mul_assoc, hε_sq, one_mul]
    have hM1 : M 1 1 = ε * q.1.2 := by rw [hnorm.2, ← mul_assoc, hε_sq, one_mul]
    have hM_mul : ∀ j, M 1 j = (p.1.1 : ℤ) * γ 0 j + p.1.2 * γ 1 j := fun j ↦ by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (poincareMatrix_bottom p).1, (poincareMatrix_bottom p).2]
    have hcocycle : ((M 1 0 : ℤ) : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) =
        ((p.1.1 : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp only [eq_intCast, Complex.ofReal_intCast]
      rw [eq_comm, add_mul, mul_assoc (p.1.1 : ℂ), div_mul_cancel₀ _ hden_γ, hM_mul 0, hM_mul 1]; push_cast; ring
    have hε_zpow : (ε : ℂ) ^ (-(k : ℤ)) = (ε : ℂ) := by rcases hε with h1 | h1 <;> simp [h1, zpow_neg, zpow_natCast, hk.neg_one_pow]
    have hj_pow : (((p.1.1 : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ))) *
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-(k : ℤ)) =
        (ε : ℂ) * ((q.1.1 : ℂ) * (τ : ℂ) + (q.1.2 : ℂ)) ^ (-(k : ℤ)) := by
      rw [← mul_zpow, ← hcocycle, hM0, hM1, show ((ε * (q.1.1 : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((ε * q.1.2 : ℤ) : ℂ) =
        (ε : ℂ) * ((q.1.1 : ℂ) * (τ : ℂ) + (q.1.2 : ℂ)) by push_cast; ring, mul_zpow, hε_zpow]
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • (γ • τ) : UpperHalfPlane) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix q • τ : UpperHalfPlane) : ℂ)) := by
      rw [← mul_smul]; rcases hε with hε1 | hε1
      · exact exp_two_pi_i_nat_sl_eq_of_bottom_eq (by rw [(poincareMatrix_bottom q).1, hnorm.1, hε1, one_mul])
          (by rw [(poincareMatrix_bottom q).2, hnorm.2, hε1, one_mul]) n τ
      · have hnegM : (-M : SL(2, ℤ)) • τ = M • τ := by
          ext; simp only [UpperHalfPlane.coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.coe_neg,
            Matrix.neg_apply, eq_intCast, Int.cast_neg, Complex.ofReal_neg, neg_mul]
          rw [← neg_add, ← neg_add, neg_div_neg_eq]
        rw [← hnegM]; exact exp_two_pi_i_nat_sl_eq_of_bottom_eq (by rw [(poincareMatrix_bottom q).1, hnorm.1, hε1]; simp [M])
          (by rw [(poincareMatrix_bottom q).2, hnorm.2, hε1]; simp [M]) n τ
    have hchi : starRingEnd ℂ (χ (p.1.2 : ZMod N)) = (ε : ℂ) * χ ((γ 1 1 : ℤ) : ZMod N) * starRingEnd ℂ (χ (q.1.2 : ZMod N)) := by
      have hM11_mod : (M 1 1 : ZMod N) = (p.1.2 : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) := by
        obtain ⟨r, hr⟩ := poincareRow_dvd p; rw [hM_mul 1, hr]; push_cast; simp [ZMod.natCast_self]
      have h1 : χ (p.1.2 : ZMod N) * χ ((γ 1 1 : ℤ) : ZMod N) = (ε : ℂ) * χ (q.1.2 : ZMod N) := by
        rw [← map_mul, ← hM11_mod, hM1]; push_cast; rw [map_mul]; rcases hε with h1 | h1 <;> simp [h1, hodd]
      have hε_conj : starRingEnd ℂ (ε : ℂ) = (ε : ℂ) := by rcases hε with h1 | h1 <;> simp [h1]
      have h2 := congr_arg (starRingEnd ℂ) h1; simp only [map_mul, hε_conj] at h2
      calc starRingEnd ℂ (χ (p.1.2 : ZMod N))
          = (starRingEnd ℂ (χ (p.1.2 : ZMod N)) * starRingEnd ℂ (χ ((γ 1 1 : ℤ) : ZMod N))) *
              χ ((γ 1 1 : ℤ) : ZMod N) := by rw [mul_assoc, conj_dirichletChar_mul_self χ hunit_dγ, mul_one]
        _ = _ := by rw [h2]; ring
    unfold poincareTerm
    calc _ = starRingEnd ℂ (χ (p.1.2 : ZMod N)) * (((p.1.1 : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ)) *
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-(k : ℤ))) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • (γ • τ) : UpperHalfPlane) : ℂ)) := by ring
      _ = ((ε * ε : ℤ) : ℂ) * χ ((γ 1 1 : ℤ) : ZMod N) * (starRingEnd ℂ (χ (q.1.2 : ZMod N)) *
            ((q.1.1 : ℂ) * (τ : ℂ) + (q.1.2 : ℂ)) ^ (-(k : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix q • τ : UpperHalfPlane) : ℂ))) := by
          rw [hchi, hj_pow, hexp_eq]; push_cast; ring
      _ = _ := by rw [hε_sq, Int.cast_one, one_mul]
  calc _ = ∑' p : PoincareRow N, ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-(k : ℤ)) * poincareTerm k N (⇑χ) n p (γ • τ) := by
          unfold poincareSeries; rw [← hsum_gτ.tsum_mul_left]
    _ = ∑' p : PoincareRow N, χ ((γ 1 1 : ℤ) : ZMod N) * poincareTerm k N (⇑χ) n (e p) τ := tsum_congr hterm
    _ = χ ((γ 1 1 : ℤ) : ZMod N) * ∑' p : PoincareRow N, poincareTerm k N (⇑χ) n (e p) τ :=
        (hsum_τ.comp_injective e.injective).tsum_mul_left _
    _ = _ := by rw [e.tsum_eq (fun p : PoincareRow N ↦ poincareTerm k N (⇑χ) n p τ)]; rfl

private lemma norm_kloostermanSum_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (m n : ℤ) (c : ℕ) : ‖kloostermanSum N (⇑χ) m n c‖ ≤ (c : ℝ) := by
  unfold kloostermanSum; split_ifs with hc0 hc1
  · simp [hc0]
  · simp [hc1]
  · have : NeZero c := ⟨hc0⟩; refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x : (ZMod c)ˣ, ‖χ ((x.1.val : ℕ) : ZMod N) * Complex.exp (2 * Real.pi * Complex.I *
        (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ))‖ ≤ 1 := fun x ↦ by
      rw [norm_mul, Complex.norm_exp, show (2 * Real.pi * Complex.I * (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) +
          n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)).re = 0 by
        rw [show 2 * Real.pi * Complex.I * (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ) =
            ((2 * Real.pi * ((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ) : ℤ) : ℝ) / (c : ℝ)) : ℂ) *
              Complex.I by push_cast; ring]; simp]
      rw [Real.exp_zero, mul_one]; exact norm_dirichletChar_le_one χ _
    calc ∑ x : (ZMod c)ˣ, _ ≤ ∑ _x : (ZMod c)ˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (Nat.totient c : ℝ) := by simp [ZMod.card_units_eq_totient]
      _ ≤ (c : ℝ) := by exact_mod_cast Nat.totient_le c

private lemma summable_inv_succ_pow {k : ℕ} (hk3 : 3 ≤ k) : Summable fun a : ℕ ↦ ((a + 1 : ℝ) ^ (k - 1))⁻¹ := by
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < k - 1))

private lemma norm_poincareFourierTerm_le {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C)
    (hB : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 ≤ β → ‖besselIntegral k α β‖ ≤ C * α ^ (k - 1)) (a : ℕ) :
    ‖((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ) (m : ℤ) (n : ℤ) (N * (a + 1)) *
      besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)‖ ≤ C * (m : ℝ) ^ (k - 1) * ((a + 1 : ℝ) ^ (k - 1))⁻¹ := by
  have : NeZero N := ⟨by omega⟩; set c : ℕ := N * (a + 1)
  have hc_real_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.mul_pos hN (Nat.succ_pos a))
  have ha1_le_c : (a + 1 : ℝ) ≤ c := by exact_mod_cast Nat.le_mul_of_pos_left (a + 1) hN
  rw [norm_mul, norm_mul, norm_zpow, Complex.norm_natCast]
  have h1 : (c : ℝ) ^ (-(k : ℤ)) = ((c : ℝ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have h2 := norm_kloostermanSum_le χ (m : ℤ) (n : ℤ) c
  have h3 := hB (m : ℝ) (Nat.cast_pos.mpr hm) ((n : ℝ) / (c : ℝ) ^ 2) (by positivity)
  have h4 : ((c : ℝ) ^ k)⁻¹ * (c : ℝ) = ((c : ℝ) ^ (k - 1))⁻¹ := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [mul_inv, inv_mul_cancel_right₀ hc_real_pos.ne']
  have h5 : ((c : ℝ) ^ (k - 1))⁻¹ ≤ ((a + 1 : ℝ) ^ (k - 1))⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) ha1_le_c (k - 1))
  calc _ ≤ ((c : ℝ) ^ k)⁻¹ * (c : ℝ) * (C * (m : ℝ) ^ (k - 1)) := by rw [h1]; gcongr
    _ = C * (m : ℝ) ^ (k - 1) * ((c : ℝ) ^ (k - 1))⁻¹ := by rw [h4]; ring
    _ ≤ _ := by gcongr

/-- Absolute convergence of the Kloosterman–Bessel sum for `poincareFourierCoeff` (`3 ≤ k`). -/
theorem summable_norm_poincareFourierCoeff {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Summable fun a : ℕ ↦ ‖((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) *
      kloostermanSum N (⇑χ) (m : ℤ) (n : ℤ) (N * (a + 1)) * besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)‖ := by
  have _ := hn; obtain ⟨C, hC, hB⟩ := norm_besselIntegral_le hk3
  exact ((summable_inv_succ_pow hk3).mul_left (C * (m : ℝ) ^ (k - 1))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_poincareFourierTerm_le hk3 hN χ hm hC hB)

/-- Polynomial growth bound `‖poincareFourierCoeff k N χ n m‖ ≤ C · m^{k - 1}` (`3 ≤ k`). -/
theorem norm_poincareFourierCoeff_le {k N : ℕ} (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ‖poincareFourierCoeff k N (⇑χ) n m‖ ≤ C * (m : ℝ) ^ (k - 1) := by
  obtain ⟨C_B, hC_B, hB⟩ := norm_besselIntegral_le hk3
  set S : ℝ := ∑' a : ℕ, ((a + 1 : ℝ) ^ (k - 1))⁻¹; have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨1 + C_B * S, by positivity, fun m hm ↦ ?_⟩
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hm)
  have hsum := summable_norm_poincareFourierCoeff hk3 hN χ hn hm
  have htsum_le : ‖∑' a : ℕ, ((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) * kloostermanSum N (⇑χ) (m : ℤ) (n : ℤ) (N * (a + 1)) *
      besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)‖ ≤ C_B * (m : ℝ) ^ (k - 1) * S :=
    (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum (norm_poincareFourierTerm_le hk3 hN χ hm hC_B hB)
      ((summable_inv_succ_pow hk3).mul_left _)).trans_eq tsum_mul_left)
  have hdelta : ‖(if m = n then (1 : ℂ) else 0)‖ ≤ (m : ℝ) ^ (k - 1) := by
    split_ifs <;> simp only [norm_one, norm_zero] <;> [exact hmk1; positivity]
  unfold poincareFourierCoeff; exact (norm_add_le _ _).trans ((add_le_add hdelta htsum_le).trans_eq (by ring))

private lemma conj_kloostermanSum_inv {N : ℕ} (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    (hodd : χ (-1 : ZMod N) = -1) (m n : ℤ) {c : ℕ} (hc_pos : 0 < c) (hdvd : N ∣ c) :
    starRingEnd ℂ (kloostermanSum N (⇑χ⁻¹) m n c) = -kloostermanSum N (⇑χ) m n c := by
  have : NeZero N := ⟨by omega⟩
  have hN_ne_one : N ≠ 1 := by
    rintro rfl; have h1 : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _; rw [h1, map_one] at hodd; norm_num at hodd
  have hc_ne_zero : c ≠ 0 := hc_pos.ne'; have hc_ne_one : c ≠ 1 := fun h1 ↦ hN_ne_one (Nat.dvd_one.mp (h1 ▸ hdvd))
  have : NeZero c := ⟨hc_ne_zero⟩
  unfold kloostermanSum; simp only [hc_ne_zero, ↓reduceDIte, hc_ne_one, ↓reduceIte, map_sum, map_mul]
  rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [← Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ (fun _ ↦ rfl)]
  dsimp [Equiv.neg]; simp only [← Units.val_neg]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hchi : starRingEnd ℂ (χ⁻¹ ((x.1.val : ℕ) : ZMod N)) = -χ (((-x).1.val : ℕ) : ZMod N) := by
    have hdvd_sum : c ∣ (-x).1.val + x.1.val := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
    have hx_neg : (((-x).1.val : ℕ) : ZMod N) = -((x.1.val : ℕ) : ZMod N) :=
      eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact hdvd.trans hdvd_sum)
    rw [hx_neg, show -((x.1.val : ℕ) : ZMod N) = (-1 : ZMod N) * ((x.1.val : ℕ) : ZMod N) by ring, map_mul, hodd, neg_one_mul, neg_neg]
    by_cases hu : IsUnit ((x.1.val : ℕ) : ZMod N)
    · rw [MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_left (conj_dirichletChar_mul_self χ hu), RingHomCompTriple.comp_apply, RingHom.id_apply]
    · rw [MulChar.inv_apply_eq_inv', MulChar.map_nonunit χ hu, inv_zero, map_zero]
  have hexp : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((m * (((-x)⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * ((-x).1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)) := by
    rw [← Complex.exp_conj]
    have hconj_arg : starRingEnd ℂ (2 * Real.pi * Complex.I * (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)) =
        -(2 * Real.pi * Complex.I * (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, Complex.conj_natCast, map_ofNat]; ring
    have hdvd1 : (c : ℤ) ∣ ((-x).1.val : ℤ) + (x.1.val : ℤ) := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
    have hdvd2 : (c : ℤ) ∣ (((-x)⁻¹ : (ZMod c)ˣ).1.val : ℤ) + ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [show ((-x)⁻¹ : (ZMod c)ˣ) = -(x⁻¹) by simp]
    obtain ⟨k₁, hk₁⟩ := hdvd1; obtain ⟨k₂, hk₂⟩ := hdvd2; have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc_ne_zero
    have hnumC : ((m * (((-x)⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * ((-x).1.val : ℤ) : ℤ) : ℂ) =
        -((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ) : ℤ) : ℂ) + (c : ℂ) * ((m * k₂ + n * k₁ : ℤ) : ℂ) := by
      exact_mod_cast (show (m * (((-x)⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * ((-x).1.val : ℤ)) =
        -(m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) + (c : ℤ) * (m * k₂ + n * k₁) by linear_combination m * hk₂ + n * hk₁)
    rw [hconj_arg, show 2 * Real.pi * Complex.I * (((m * (((-x)⁻¹ : (ZMod c)ˣ).1.val : ℤ) +
          n * ((-x).1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ) = -(2 * Real.pi * Complex.I *
          (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ)) +
          (((m * k₂ + n * k₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by rw [hnumC]; field_simp [hcC],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hchi, hexp]; ring

/-- Complex conjugation law for Poincaré Fourier coefficients (`Odd k ≥ 3`, `χ(-1) = -1`). -/
theorem conj_poincareFourierCoeff {k N : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ N) (hodd : χ (-1 : ZMod N) = -1)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    starRingEnd ℂ (poincareFourierCoeff k N (⇑χ⁻¹) n m) = poincareFourierCoeff k N (⇑χ) n m := by
  have _ := hn; have _ := hm; unfold poincareFourierCoeff
  rw [map_add, show starRingEnd ℂ (if m = n then (1 : ℂ) else 0) = if m = n then (1 : ℂ) else 0 by split_ifs <;> simp, Complex.conj_tsum]
  congr 1; refine tsum_congr fun a ↦ ?_
  rw [map_mul, map_mul, map_zpow₀, Complex.conj_natCast,
    conj_kloostermanSum_inv hN χ hodd (m : ℤ) (n : ℤ) (Nat.mul_pos hN (Nat.succ_pos a)) (dvd_mul_right N _),
    conj_besselIntegral hk3, hk.neg_one_pow, neg_one_mul]
  ring

end Lib.HilbertGalois.Rational
