module

public import Lib.HilbertGalois.Quaternion.EllipticOrbital1D
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Mathlib.Tactic.Lemma

/-!
# Joint integrability of the twisted pair majorant on `ℍ × ℍ` (`k ≥ 3`)

`hypCoshInv u v = 1 / cosh (d(u, v) / 2)` is the invariant point-pair function with
`‖K_k(u, v)‖ (Im u)^{k/2} (Im v)^{k/2} = hypCoshInv u v ^ k`.

* `hypCoshInv_smul`, `hypCoshInv_le_one`, `hypCoshInv_mul_le` (quasi-triangle inequality
  `a(u, w) a(w, v) ≤ 2 a(u, v)`), `integral_hypCoshInv_cube` (Godement: `∫ a(z, w)³ dμ(w) = 8π`).
* `hypCoshInv_elliptic_le`: for `g` conjugate to a rotation with fixed point `p`,
  `a(z, g z) ≤ a(z, p)² / |sin θ|`.
* `integrable_hypPairMajorant`: `(z, w) ↦ a(z, g₁ w)^k a(w, g₂ z)^k` is integrable on `ℍ × ℍ` for
  `k ≥ 3` when `g₁ g₂` is elliptic. The proof splits `(a a')³ = (a a')^{3/2} (a a')^{3/2}`, bounds one
  factor by `(2 a(z, g₁ g₂ z))^{3/2}` and the other by `(a³ + a'³) / 2`; this works at `k = 3`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped ComplexConjugate

namespace Lib.HilbertGalois

/-- `1 / cosh (d(u, v) / 2)` for the hyperbolic distance `d` on `ℍ`. -/
def hypCoshInv (u v : UpperHalfPlane) : ℝ :=
  Real.sqrt (u.im * v.im) * (2 * ‖(u : ℂ) - conj (v : ℂ)‖⁻¹)

private lemma norm_half_aux (u v : UpperHalfPlane) :
    ‖((u : ℂ) - conj (v : ℂ)) / (2 * Complex.I)‖⁻¹ = 2 * ‖(u : ℂ) - conj (v : ℂ)‖⁻¹ := by
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, inv_div, div_eq_mul_inv]

theorem sub_conj_norm_pos (u v : UpperHalfPlane) : 0 < ‖(u : ℂ) - conj (v : ℂ)‖ :=
  norm_pos_iff.mpr (sub_conj_ne_zero u v)

theorem hypCoshInv_nonneg (u v : UpperHalfPlane) : 0 ≤ hypCoshInv u v :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (inv_nonneg.mpr (norm_nonneg _)))

theorem hypCoshInv_le_one (u v : UpperHalfPlane) : hypCoshInv u v ≤ 1 := by
  have hC := sub_conj_norm_pos u v
  have him : u.im + v.im ≤ ‖(u : ℂ) - conj (v : ℂ)‖ := by
    have h := Complex.abs_im_le_norm ((u : ℂ) - conj (v : ℂ))
    have him' : ((u : ℂ) - conj (v : ℂ)).im = u.im + v.im := by
      simp [UpperHalfPlane.coe_im]
    rwa [him', abs_of_pos (add_pos u.im_pos v.im_pos)] at h
  have hs : Real.sqrt (u.im * v.im) ≤ (u.im + v.im) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by have := u.im_pos; have := v.im_pos; linarith,
      by nlinarith [sq_nonneg (u.im - v.im)]⟩
  rw [hypCoshInv, ← mul_assoc, ← div_eq_mul_inv, div_le_one hC]
  linarith

/-- `‖K_k(u, v)‖ (Im u)^{k/2} (Im v)^{k/2} = hypCoshInv u v ^ k`. -/
theorem hypCoshInv_pow (k : ℕ) (u v : UpperHalfPlane) :
    hypCoshInv u v ^ k =
      ‖bergmanFactor1D k u v‖ * u.im ^ ((k : ℝ) / 2) * v.im ^ ((k : ℝ) / 2) := by
  rw [hypCoshInv, bergmanFactor1D, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, norm_half_aux,
    Real.rpow_div_two_eq_sqrt _ u.im_pos.le, Real.rpow_div_two_eq_sqrt _ v.im_pos.le,
    Real.rpow_natCast, Real.rpow_natCast, Real.sqrt_mul u.im_pos.le]
  ring

theorem hypCoshInv_comm (u v : UpperHalfPlane) : hypCoshInv u v = hypCoshInv v u := by
  rw [hypCoshInv, hypCoshInv, mul_comm u.im, ← Complex.norm_conj ((u : ℂ) - conj (v : ℂ)), map_sub,
    Complex.conj_conj, norm_sub_rev]

/-- `Im (g w)^{k/2} = (det g)^{k/2} (Im w)^{k/2} |c w + d|^{-k}`. -/
theorem im_smul_rpow_half (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (w : UpperHalfPlane) :
    (g • w).im ^ ((k : ℝ) / 2) =
      (g.det : ℝ) ^ ((k : ℝ) / 2) * w.im ^ ((k : ℝ) / 2) *
        ‖UpperHalfPlane.denom g w‖ ^ (-(k : ℤ)) := by
  have hd : 0 < ‖UpperHalfPlane.denom g w‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero g w)
  rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, ← Complex.sq_norm,
    Real.div_rpow (mul_nonneg hg.le w.im_pos.le) (sq_nonneg _), Real.mul_rpow hg.le w.im_pos.le,
    Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq hd.le, Real.rpow_natCast, zpow_neg,
    zpow_natCast, div_eq_mul_inv]

theorem hypCoshInv_smul {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ)) (u v : UpperHalfPlane) :
    hypCoshInv (g • u) (g • v) = hypCoshInv u v := by
  have hB := congrArg norm (bergmanFactor1D_smul 1 hg u v)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, norm_zpow,
    norm_zpow, Real.norm_of_nonneg (Real.rpow_nonneg hg.le _)] at hB
  rw [← pow_one (hypCoshInv (g • u) (g • v)), ← pow_one (hypCoshInv u v), hypCoshInv_pow,
    hypCoshInv_pow, im_smul_rpow_half 1 hg u, im_smul_rpow_half 1 hg v, ← hB]
  ring

private lemma norm_sub_le_norm_sub_conj_aux (u w : UpperHalfPlane) :
    ‖(u : ℂ) - (w : ℂ)‖ ≤ ‖(u : ℂ) - conj (w : ℂ)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  nlinarith [mul_pos u.im_pos w.im_pos]

/-- Quasi-triangle inequality `cosh (d(u,v)/2) ≤ 2 cosh (d(u,w)/2) cosh (d(w,v)/2)`. -/
theorem hypCoshInv_mul_le (u w v : UpperHalfPlane) :
    hypCoshInv u w * hypCoshInv w v ≤ 2 * hypCoshInv u v := by
  have hA := sub_conj_norm_pos u w
  have hB := sub_conj_norm_pos w v
  have hC := sub_conj_norm_pos u v
  have hkey : w.im * ‖(u : ℂ) - conj (v : ℂ)‖ ≤
      ‖(u : ℂ) - conj (w : ℂ)‖ * ‖(w : ℂ) - conj (v : ℂ)‖ := by
    have hid : ((u : ℂ) - conj (v : ℂ)) * ((w : ℂ) - conj (w : ℂ)) =
        ((u : ℂ) - conj (w : ℂ)) * ((w : ℂ) - conj (v : ℂ)) -
          ((u : ℂ) - (w : ℂ)) * (conj (w : ℂ) - conj (v : ℂ)) := by ring
    have hw : ‖(w : ℂ) - conj (w : ℂ)‖ = 2 * w.im := by
      have h : (w : ℂ) - conj (w : ℂ) = ((2 * w.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [UpperHalfPlane.coe_im, two_mul]
      rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by have := w.im_pos; linarith)]
    have h1 := norm_sub_le_norm_sub_conj_aux u w
    have h2 : ‖conj (w : ℂ) - conj (v : ℂ)‖ ≤ ‖(w : ℂ) - conj (v : ℂ)‖ := by
      rw [← map_sub, Complex.norm_conj]; exact norm_sub_le_norm_sub_conj_aux w v
    have h3 := congrArg norm hid
    rw [norm_mul, hw] at h3
    have h4 : ‖((u : ℂ) - conj (w : ℂ)) * ((w : ℂ) - conj (v : ℂ)) -
        ((u : ℂ) - (w : ℂ)) * (conj (w : ℂ) - conj (v : ℂ))‖ ≤
        ‖(u : ℂ) - conj (w : ℂ)‖ * ‖(w : ℂ) - conj (v : ℂ)‖ +
          ‖(u : ℂ) - (w : ℂ)‖ * ‖conj (w : ℂ) - conj (v : ℂ)‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    have h5 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    linarith
  have h1 : w.im * (‖(u : ℂ) - conj (w : ℂ)‖⁻¹ * ‖(w : ℂ) - conj (v : ℂ)‖⁻¹) ≤
      ‖(u : ℂ) - conj (v : ℂ)‖⁻¹ := by
    rw [← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (mul_pos hA hB), ← div_eq_inv_mul,
      le_div_iff₀ hC]
    exact hkey
  have hq : Real.sqrt w.im * Real.sqrt w.im = w.im := Real.mul_self_sqrt w.im_pos.le
  rw [hypCoshInv, hypCoshInv, hypCoshInv, Real.sqrt_mul u.im_pos.le, Real.sqrt_mul w.im_pos.le,
    Real.sqrt_mul u.im_pos.le]
  calc Real.sqrt u.im * Real.sqrt w.im * (2 * ‖(u : ℂ) - conj (w : ℂ)‖⁻¹) *
        (Real.sqrt w.im * Real.sqrt v.im * (2 * ‖(w : ℂ) - conj (v : ℂ)‖⁻¹))
      = 4 * (Real.sqrt u.im * Real.sqrt v.im) * ((Real.sqrt w.im * Real.sqrt w.im) *
          (‖(u : ℂ) - conj (w : ℂ)‖⁻¹ * ‖(w : ℂ) - conj (v : ℂ)‖⁻¹)) := by ring
    _ ≤ 4 * (Real.sqrt u.im * Real.sqrt v.im) * ‖(u : ℂ) - conj (v : ℂ)‖⁻¹ := by
        rw [hq]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (Real.sqrt u.im * Real.sqrt v.im * (2 * ‖(u : ℂ) - conj (v : ℂ)‖⁻¹)) := by ring

theorem continuous_hypCoshInv :
    Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ hypCoshInv q.1 q.2 := by
  have h1 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      (q.1 : ℂ) - conj (q.2 : ℂ) :=
    (UpperHalfPlane.continuous_coe.comp continuous_fst).sub
      (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp continuous_snd))
  exact (Real.continuous_sqrt.comp ((UpperHalfPlane.continuous_im.comp continuous_fst).mul
    (UpperHalfPlane.continuous_im.comp continuous_snd))).mul
    (continuous_const.mul ((continuous_norm.comp h1).inv₀ fun q ↦ (sub_conj_norm_pos _ _).ne'))

/-- Godement: `w ↦ a(z, w)³` is integrable on `ℍ`. -/
theorem integrable_hypCoshInv_cube (z : UpperHalfPlane) :
    Integrable (fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3) volume := by
  have hfun : (fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3) = fun w ↦
      z.im ^ (((3 : ℕ) : ℝ) / 2) * (‖bergmanFactor1D 3 z w‖ * w.im ^ (((3 : ℕ) : ℝ) / 2)) :=
    funext fun w ↦ by rw [hypCoshInv_pow]; ring
  rw [hfun]
  exact (integrable_bergmanFactor1D_norm 3 le_rfl z).const_mul _

/-- Godement: `∫ a(z, w)³ dμ(w) = 8π`. -/
theorem integral_hypCoshInv_cube (z : UpperHalfPlane) :
    ∫ w : UpperHalfPlane, hypCoshInv z w ^ 3 = 8 * Real.pi := by
  have hfun : (fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3) = fun w ↦
      z.im ^ (((3 : ℕ) : ℝ) / 2) * (‖bergmanFactor1D 3 z w‖ * w.im ^ (((3 : ℕ) : ℝ) / 2)) :=
    funext fun w ↦ by rw [hypCoshInv_pow]; ring
  rw [hfun, integral_const_mul, integral_bergmanFactor1D_norm 3 le_rfl z]
  norm_num

private lemma pair_cube_bound_aux {x y A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y ≤ 2 * A) :
    (x * y) ^ 3 ≤ Real.sqrt (2 * A) ^ 3 * ((x ^ 3 + y ^ 3) / 2) := by
  have hpq : Real.sqrt x * Real.sqrt y ≤ Real.sqrt (2 * A) := by
    rw [← Real.sqrt_mul hx]; exact Real.sqrt_le_sqrt hxy
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 ≤ p ∧ p ^ 2 = x := ⟨_, Real.sqrt_nonneg x, Real.sq_sqrt hx⟩
  obtain ⟨q, hq0, rfl⟩ : ∃ q, 0 ≤ q ∧ q ^ 2 = y := ⟨_, Real.sqrt_nonneg y, Real.sq_sqrt hy⟩
  rw [Real.sqrt_sq hp0, Real.sqrt_sq hq0] at hpq
  have h1 : (p * q) ^ 3 ≤ Real.sqrt (2 * A) ^ 3 := pow_le_pow_left₀ (mul_nonneg hp0 hq0) hpq 3
  have h2 : (p * q) ^ 3 ≤ ((p ^ 2) ^ 3 + (q ^ 2) ^ 3) / 2 := by
    nlinarith [sq_nonneg (p ^ 3 - q ^ 3)]
  calc (p ^ 2 * q ^ 2) ^ 3 = (p * q) ^ 3 * (p * q) ^ 3 := by ring
    _ ≤ Real.sqrt (2 * A) ^ 3 * (((p ^ 2) ^ 3 + (q ^ 2) ^ 3) / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The majorant `a(z, g₁ w)^k a(w, g₂ z)^k` of the twisted pair integrand. -/
def hypPairMajorant (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) (q : UpperHalfPlane × UpperHalfPlane) : ℝ :=
  hypCoshInv q.1 (g₁ • q.2) ^ k * hypCoshInv q.2 (g₂ • q.1) ^ k

theorem continuous_hypPairMajorant (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) :
    Continuous (hypPairMajorant k g₁ g₂) :=
  ((continuous_hypCoshInv.comp
      (continuous_fst.prodMk ((continuous_const_smul g₁).comp continuous_snd))).pow k).mul
    ((continuous_hypCoshInv.comp
      (continuous_snd.prodMk ((continuous_const_smul g₂).comp continuous_fst))).pow k)

/-- **Joint integrability of the twisted pair majorant**, `k ≥ 3`, `g₁ g₂` elliptic. -/
theorem integrable_hypPairMajorant {k : ℕ} (hk : 3 ≤ k) (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₁ : 0 < (g₁.det : ℝ)) {p : UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (hell : ∀ z : UpperHalfPlane, hypCoshInv z ((g₁ * g₂) • z) ≤ C * hypCoshInv z p ^ 2) :
    Integrable (hypPairMajorant k g₁ g₂) (volume.prod volume) := by
  have hcont := continuous_hypPairMajorant k g₁ g₂
  have hm0 : ∀ q, 0 ≤ hypPairMajorant k g₁ g₂ q := fun q ↦
    mul_nonneg (pow_nonneg (hypCoshInv_nonneg _ _) k) (pow_nonneg (hypCoshInv_nonneg _ _) k)
  have hb : ∀ z w : UpperHalfPlane, hypPairMajorant k g₁ g₂ (z, w) ≤
      Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 *
        ((hypCoshInv z (g₁ • w) ^ 3 + hypCoshInv (g₂ • z) w ^ 3) / 2) := by
    intro z w
    have hx0 : 0 ≤ hypCoshInv z (g₁ • w) := hypCoshInv_nonneg _ _
    have hy0 : 0 ≤ hypCoshInv w (g₂ • z) := hypCoshInv_nonneg _ _
    have hxy1 : hypCoshInv z (g₁ • w) * hypCoshInv w (g₂ • z) ≤ 1 :=
      (mul_le_of_le_one_right hx0 (hypCoshInv_le_one _ _)).trans (hypCoshInv_le_one _ _)
    have hyy : hypCoshInv w (g₂ • z) = hypCoshInv (g₁ • w) ((g₁ * g₂) • z) := by
      rw [mul_smul, hypCoshInv_smul hg₁]
    have hxyA : hypCoshInv z (g₁ • w) * hypCoshInv w (g₂ • z) ≤
        2 * (C * hypCoshInv z p ^ 2) := by
      rw [hyy]
      exact (hypCoshInv_mul_le z (g₁ • w) _).trans (by have := hell z; linarith)
    have hsq : Real.sqrt (2 * (C * hypCoshInv z p ^ 2)) = Real.sqrt (2 * C) * hypCoshInv p z := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (hypCoshInv_nonneg _ _),
        hypCoshInv_comm z p]
    calc hypPairMajorant k g₁ g₂ (z, w)
        = (hypCoshInv z (g₁ • w) * hypCoshInv w (g₂ • z)) ^ k := by
          rw [hypPairMajorant, mul_pow]
      _ ≤ (hypCoshInv z (g₁ • w) * hypCoshInv w (g₂ • z)) ^ 3 :=
          pow_le_pow_of_le_one (mul_nonneg hx0 hy0) hxy1 hk
      _ ≤ Real.sqrt (2 * (C * hypCoshInv z p ^ 2)) ^ 3 *
            ((hypCoshInv z (g₁ • w) ^ 3 + hypCoshInv w (g₂ • z) ^ 3) / 2) :=
          pair_cube_bound_aux hx0 hy0 hxyA
      _ = Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 *
            ((hypCoshInv z (g₁ • w) ^ 3 + hypCoshInv (g₂ • z) w ^ 3) / 2) := by
          rw [hsq, hypCoshInv_comm w]; ring
  have hmp : ∀ z : UpperHalfPlane, ∫ w : UpperHalfPlane, hypCoshInv z (g₁ • w) ^ 3 =
      ∫ w : UpperHalfPlane, hypCoshInv z w ^ 3 := fun z ↦
    (measurePreserving_smul g₁ volume).integral_comp (measurableEmbedding_const_smul g₁)
      (fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3)
  have hI1 : ∀ z : UpperHalfPlane,
      Integrable (fun w : UpperHalfPlane ↦ hypCoshInv z (g₁ • w) ^ 3) volume := fun z ↦ by
    have h := ((measurePreserving_smul g₁ volume).integrable_comp_emb
      (measurableEmbedding_const_smul g₁)).mpr (integrable_hypCoshInv_cube z)
    exact h
  have hI2 : ∀ z : UpperHalfPlane,
      Integrable (fun w : UpperHalfPlane ↦ hypCoshInv (g₂ • z) w ^ 3) volume :=
    fun z ↦ integrable_hypCoshInv_cube _
  have hbI : ∀ z : UpperHalfPlane, Integrable (fun w : UpperHalfPlane ↦
      Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 *
        ((hypCoshInv z (g₁ • w) ^ 3 + hypCoshInv (g₂ • z) w ^ 3) / 2)) volume :=
    fun z ↦ (((hI1 z).add (hI2 z)).div_const 2).const_mul _
  have hin : ∀ z : UpperHalfPlane,
      Integrable (fun w : UpperHalfPlane ↦ hypPairMajorant k g₁ g₂ (z, w)) volume := fun z ↦
    (hbI z).mono' (hcont.comp (Continuous.prodMk_right z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (hm0 _)]; exact hb z w)
  refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hin, ?_⟩
  have hSint : Integrable (fun z : UpperHalfPlane ↦
      Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 * (8 * Real.pi)) volume :=
    ((integrable_hypCoshInv_cube p).const_mul _).mul_const _
  refine hSint.mono' hcont.aestronglyMeasurable.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ norm_nonneg _)]
  calc ∫ w : UpperHalfPlane, ‖hypPairMajorant k g₁ g₂ (z, w)‖
      ≤ ∫ w : UpperHalfPlane, Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 *
          ((hypCoshInv z (g₁ • w) ^ 3 + hypCoshInv (g₂ • z) w ^ 3) / 2) :=
        integral_mono (hin z).norm (hbI z) fun w ↦ by
          rw [Real.norm_of_nonneg (hm0 _)]; exact hb z w
    _ = Real.sqrt (2 * C) ^ 3 * hypCoshInv p z ^ 3 * (8 * Real.pi) := by
        rw [integral_const_mul, integral_div, integral_add (hI1 z) (hI2 z), hmp,
          integral_hypCoshInv_cube, integral_hypCoshInv_cube]
        ring

/-- For a rotation `R_θ` about `i`: `a(z, R_θ z) ≤ a(z, i)² / |sin θ|`. -/
theorem hypCoshInv_rotGL2_le {θ : ℝ} (hsin : Real.sin θ ≠ 0) (z : UpperHalfPlane) :
    hypCoshInv z (rotGL2 θ • z) ≤ |Real.sin θ|⁻¹ * hypCoshInv z UpperHalfPlane.I ^ 2 := by
  have hg : 0 < ((rotGL2 θ).det : ℝ) := by
    simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hdet1 : ((rotGL2 θ).det : ℝ) = 1 := by
    simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hD0 : UpperHalfPlane.denom (rotGL2 θ) z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have hdzc : conj (UpperHalfPlane.denom (rotGL2 θ) z) ≠ 0 := by simp [hD0]
  have hDpos : 0 < ‖UpperHalfPlane.denom (rotGL2 θ) z‖ := norm_pos_iff.mpr hD0
  have hX := sub_conj_norm_pos z (rotGL2 θ • z)
  have hsmul : ((z : ℂ) - conj (((rotGL2 θ • z : UpperHalfPlane) : ℂ))) *
        conj (UpperHalfPlane.denom (rotGL2 θ) z) =
      (Real.sin θ : ℂ) * ((z : ℂ) * conj (z : ℂ) + 1) +
        (Real.cos θ : ℂ) * ((z : ℂ) - conj (z : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, map_div₀]; field_simp [hdzc]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, rotGL2,
      Matrix.GeneralLinearGroup.val_mk'', Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  have hre : ((Real.sin θ : ℂ) * ((z : ℂ) * conj (z : ℂ) + 1) +
      (Real.cos θ : ℂ) * ((z : ℂ) - conj (z : ℂ))).re =
      Real.sin θ * (Complex.normSq (z : ℂ) + 1) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im, Complex.add_im, Complex.mul_im, Complex.normSq_apply]
    ring
  have hn1 : 0 < Complex.normSq (z : ℂ) + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos
  have hE : |Real.sin θ| * (Complex.normSq (z : ℂ) + 1) ≤
      ‖(z : ℂ) - conj (((rotGL2 θ • z : UpperHalfPlane) : ℂ))‖ *
        ‖UpperHalfPlane.denom (rotGL2 θ) z‖ := by
    have h := Complex.abs_re_le_norm (((z : ℂ) - conj (((rotGL2 θ • z : UpperHalfPlane) : ℂ))) *
      conj (UpperHalfPlane.denom (rotGL2 θ) z))
    rw [norm_mul, Complex.norm_conj] at h
    rwa [hsmul, hre, abs_mul, abs_of_pos hn1] at h
  have him : (rotGL2 θ • z).im = z.im / Complex.normSq (UpperHalfPlane.denom (rotGL2 θ) z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet1, abs_one, one_mul]
  have hsqrt : Real.sqrt (z.im * (rotGL2 θ • z).im) =
      z.im / ‖UpperHalfPlane.denom (rotGL2 θ) z‖ := by
    rw [him, ← Complex.sq_norm, show z.im * (z.im / ‖UpperHalfPlane.denom (rotGL2 θ) z‖ ^ 2) =
      (z.im / ‖UpperHalfPlane.denom (rotGL2 θ) z‖) ^ 2 by rw [div_pow]; ring,
      Real.sqrt_sq (div_nonneg z.im_pos.le hDpos.le)]
  have hA : hypCoshInv z (rotGL2 θ • z) = 2 * z.im /
      (‖(z : ℂ) - conj (((rotGL2 θ • z : UpperHalfPlane) : ℂ))‖ *
        ‖UpperHalfPlane.denom (rotGL2 θ) z‖) := by
    rw [hypCoshInv, hsqrt, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hI : hypCoshInv z UpperHalfPlane.I ^ 2 =
      4 * z.im / (Complex.normSq (z : ℂ) + 2 * z.im + 1) := by
    have hnI : ‖(z : ℂ) - conj ((UpperHalfPlane.I : UpperHalfPlane) : ℂ)‖ ^ 2 =
        Complex.normSq (z : ℂ) + 2 * z.im + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        UpperHalfPlane.coe_I, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
      ring
    rw [hypCoshInv, UpperHalfPlane.I_im, mul_one, mul_pow, Real.sq_sqrt z.im_pos.le, mul_pow,
      inv_pow, hnI]
    ring
  have hm : 0 < Complex.normSq (z : ℂ) + 2 * z.im + 1 := by
    have := Complex.normSq_nonneg (z : ℂ); have := z.im_pos; linarith
  have h2 : Complex.normSq (z : ℂ) + 2 * z.im + 1 ≤ 2 * (Complex.normSq (z : ℂ) + 1) := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_im]
    nlinarith [sq_nonneg (z.im - 1), mul_self_nonneg (z : ℂ).re]
  have hs : 0 < |Real.sin θ| := abs_pos.mpr hsin
  rw [hA, hI, show |Real.sin θ|⁻¹ * (4 * z.im / (Complex.normSq (z : ℂ) + 2 * z.im + 1)) =
    4 * z.im / (|Real.sin θ| * (Complex.normSq (z : ℂ) + 2 * z.im + 1)) by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
    div_le_div_iff₀ (mul_pos hX hDpos) (mul_pos hs hm)]
  nlinarith [mul_nonneg z.im_pos.le (sub_nonneg.mpr hE),
    mul_nonneg (mul_nonneg z.im_pos.le hs.le) (sub_nonneg.mpr h2)]

/-- If `h g h⁻¹` acts as the rotation `R_θ`, then `a(z, g z) ≤ a(z, h⁻¹ i)² / |sin θ|`. -/
theorem hypCoshInv_elliptic_le {g h : GL (Fin 2) ℝ} (hh : 0 < (h.det : ℝ)) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0)
    (hconj : ∀ u : UpperHalfPlane, (h * g * h⁻¹) • u = rotGL2 θ • u) (z : UpperHalfPlane) :
    hypCoshInv z (g • z) ≤
      |Real.sin θ|⁻¹ * hypCoshInv z (h⁻¹ • UpperHalfPlane.I) ^ 2 := by
  have hh' : 0 < ((h⁻¹).det : ℝ) := by simpa using inv_pos.mpr hh
  have h1 : h • (g • z) = rotGL2 θ • (h • z) := by
    rw [← hconj (h • z), ← mul_smul, ← mul_smul]; congr 1; group
  calc hypCoshInv z (g • z) = hypCoshInv (h • z) (h • (g • z)) := (hypCoshInv_smul hh _ _).symm
    _ = hypCoshInv (h • z) (rotGL2 θ • (h • z)) := by rw [h1]
    _ ≤ |Real.sin θ|⁻¹ * hypCoshInv (h • z) UpperHalfPlane.I ^ 2 := hypCoshInv_rotGL2_le hsin _
    _ = |Real.sin θ|⁻¹ * hypCoshInv z (h⁻¹ • UpperHalfPlane.I) ^ 2 := by
        rw [← hypCoshInv_smul hh' (h • z) UpperHalfPlane.I, inv_smul_smul]

end Lib.HilbertGalois
