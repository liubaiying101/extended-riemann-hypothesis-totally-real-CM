module

public import Lib.HilbertGalois.Quaternion.GL2CuspCoords
public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-! # Twisted Shimizu Lemma 5 diagonal bound, central invariance, and finite det/denominator data -/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- Exact 2-point Shimizu sum-of-squares identity for `Z = z' (c conj z + d) - (a conj z + b)`. -/
theorem quadTwisted_shimizu_denom_sq_eq {a b c d D x y x' y' : ℝ} (hc : c ≠ 0) (hD : a * d - b * c = D) :
    let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ); let z' : ℂ := (x' : ℂ) + Complex.I * (y' : ℂ)
    let Z : ℂ := z' * ((c : ℂ) * conj z + (d : ℂ)) - ((a : ℂ) * conj z + (b : ℂ))
    let u : ℝ := x + d / c; let v : ℝ := x' - a / c
    ‖Z‖ ^ 2 = (c * u * v + D / c) ^ 2 + c ^ 2 * y ^ 2 * y' ^ 2 + c ^ 2 * y' ^ 2 * u ^ 2 + c ^ 2 * y ^ 2 * v ^ 2 + 2 * D * y * y' := by
  intro z z' Z u v
  have hre : Z.re = (c * u * v + D / c) + c * y * y' := by
    rw [show Z.re = x' * (c * x + d) - a * x - b + c * y * y' by
      simp only [Z, z, z', Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring, ← hD]
    dsimp only [u, v]; field_simp [hc]; ring
  have him : Z.im = c * (y' * u - y * v) := by
    rw [show Z.im = y' * (c * x + d) - x' * (c * y) + a * y by
      simp only [Z, z, z', Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
    dsimp only [u, v]; field_simp [hc]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hre, him]; field_simp [hc]; ring

/-- Ratio corollary of `quadTwisted_shimizu_denom_sq_eq` for `0 < D, y, y'`. -/
theorem quadTwisted_shimizu_ratio_sq_le {a b c d D x y x' y' : ℝ}
    (hc : c ≠ 0) (hD : a * d - b * c = D) (hD0 : 0 < D) (hy : 0 < y) (hy' : 0 < y') :
    let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ); let z' : ℂ := (x' : ℂ) + Complex.I * (y' : ℂ)
    let Z : ℂ := z' * ((c : ℂ) * conj z + (d : ℂ)) - ((a : ℂ) * conj z + (b : ℂ))
    let u : ℝ := x + d / c; let v : ℝ := x' - a / c
    (2 * Real.sqrt (y * y') / ‖Z‖) ^ 2 ≤ 4 / (c ^ 2 * y * y' + 2 * D + c ^ 2 * (y' / y) * u ^ 2 + c ^ 2 * (y / y') * v ^ 2) := by
  intro z z' Z u v; let A : ℝ := c ^ 2 * y * y' + 2 * D + c ^ 2 * (y' / y) * u ^ 2 + c ^ 2 * (y / y') * v ^ 2
  have hA_pos : 0 < A := by positivity
  have hZ_sq := quadTwisted_shimizu_denom_sq_eq hc hD (x := x) (y := y) (x' := x') (y' := y'); dsimp only at hZ_sq
  have hyA : y * y' * A = c ^ 2 * y ^ 2 * y' ^ 2 + 2 * D * y * y' + c ^ 2 * y' ^ 2 * u ^ 2 + c ^ 2 * y ^ 2 * v ^ 2 := by dsimp only [A]; field_simp [hy.ne', hy'.ne']
  have hlow : y * y' * A ≤ ‖Z‖ ^ 2 := by linarith [sq_nonneg (c * u * v + D / c)]
  have hZ_pos : 0 < ‖Z‖ ^ 2 := lt_of_lt_of_le (mul_pos (mul_pos hy hy') hA_pos) hlow
  rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (mul_pos hy hy').le, div_le_div_iff₀ hZ_pos hA_pos]; linarith

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ}

private lemma quadSigmaInfPlace_bijective_QTCD [NumberField.IsTotallyReal (quadExtField F d)] :
    Function.Bijective (quadSigmaInfPlace F d) := by
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun w₁ w₂ h ↦ ?_, rfl⟩
  have hre := congrArg realEmb h; rw [realEmb_quadSigmaInfPlace F w₁, realEmb_quadSigmaInfPlace F w₂] at hre
  have heq : realEmb w₁ = realEmb w₂ := RingHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (quadExtGalAut F d).surjective x; exact RingHom.congr_fun hre y
  have hemb : w₁.embedding = w₂.embedding := RingHom.ext fun x ↦ by
    rw [← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w₁) x, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w₂) x]
    exact congrArg Complex.ofReal (RingHom.congr_fun heq x)
  rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂, hemb]

section Pointwise

variable [NumberField.IsTotallyReal (quadExtField F d)]

/-- Pointwise twisted Shimizu (1963) Lemma 5 upper bound on `‖quadTwistedArch F k γ (hilbertXT x l)‖ₑ`
for any `γ ∈ GL₂⁺(F₀)` with `γ.1 1 0 ≠ 0`. -/
theorem quadTwistedArch_shimizu_le {k : ℕ} (hk : 3 ≤ k)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (hc : γ.1 1 0 ≠ 0) (x l : InfinitePlace (quadExtField F d) → ℝ) :
    ‖quadTwistedArch F k γ (hilbertXT x l)‖ₑ ≤
      ENNReal.ofReal ((((k : ℝ) - 1) / (4 * Real.pi)) ^ Fintype.card (InfinitePlace (quadExtField F d)) *
        2 ^ (k * Fintype.card (InfinitePlace (quadExtField F d))) *
        ∏ w : InfinitePlace (quadExtField F d),
          (realEmb w (γ.det : quadExtField F d)) ^ ((k : ℝ) / 2) *
            ((realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w + l (quadSigmaInfPlace F d w)) +
              2 * realEmb w (γ.det : quadExtField F d) +
              (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l (quadSigmaInfPlace F d w) - l w) *
                (x w + realEmb w (γ.1 1 1) / realEmb w (γ.1 1 0)) ^ 2 +
              (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w - l (quadSigmaInfPlace F d w)) *
                (x (quadSigmaInfPlace F d w) - realEmb w (γ.1 0 0) / realEmb w (γ.1 1 0)) ^ 2)
              ^ (-(k : ℝ) / 2)) := by
  let F₀ := quadExtField F d; let σ_inf := quadSigmaInfPlace F d; let z := hilbertXT x l
  have hdet_pos (w : InfinitePlace F₀) : 0 < realEmb w (γ.det : F₀) := NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w (IsTotallyReal.isReal w)
  have hdet_eq (w : InfinitePlace F₀) : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F₀) := by simp [toGLReal, RingHom.map_det]
  have hconst_nn : 0 ≤ ((k : ℝ) - 1) / (4 * Real.pi) := div_nonneg (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith) (by positivity)
  let Z_w (w : InfinitePlace F₀) : ℂ := (z (σ_inf w) : ℂ) * ((realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ)) -
    ((realEmb w (γ.1 0 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 0 1) : ℂ))
  have hden_ne (w : InfinitePlace F₀) : (realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ) ≠ 0 := by
    have h := (map_ne_zero (starRingEnd ℂ)).mpr (UpperHalfPlane.denom_ne_zero (toGLReal w γ) (z w)); simpa [UpperHalfPlane.denom, toGLReal] using h
  have hsub_eq (w : InfinitePlace F₀) : (z (σ_inf w) : ℂ) - conj ((toGLReal w γ • z w : UpperHalfPlane) : ℂ) = Z_w w / ((realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos (hdet_eq w ▸ hdet_pos w), map_div₀,
      show conj (UpperHalfPlane.num (toGLReal w γ) (z w)) = (realEmb w (γ.1 0 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 0 1) : ℂ) by simp [UpperHalfPlane.num, toGLReal],
      show conj (UpperHalfPlane.denom (toGLReal w γ) (z w)) = (realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ) by simp [UpperHalfPlane.denom, toGLReal],
      eq_div_iff (hden_ne w), sub_mul, div_mul_cancel₀ _ (hden_ne w)]
  have hZ_ne (w : InfinitePlace F₀) : Z_w w ≠ 0 := fun h0 ↦ sub_conj_ne_zero (z (σ_inf w)) (toGLReal w γ • z w) (by rw [hsub_eq w, h0, zero_div])
  have hfac_eq (w : InfinitePlace F₀) : ‖quadArchFactor1D k (toGLReal w γ) (z w) (z (σ_inf w))‖ =
      (((k : ℝ) - 1) / (4 * Real.pi)) * (realEmb w (γ.det : F₀)) ^ ((k : ℝ) / 2) * (2 / ‖Z_w w‖) ^ k * Real.exp (l w) ^ k := by
    let g := toGLReal w γ
    have hden_norm : ‖UpperHalfPlane.denom g (z w)‖ = ‖(realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ)‖ := by rw [← Complex.norm_conj]; simp [UpperHalfPlane.denom, g, toGLReal]
    have hconst_c : ‖((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ)‖ = ((k : ℝ) - 1) / (4 * Real.pi) := by rw [Complex.norm_real, Real.norm_of_nonneg hconst_nn]
    have hdet_c : ‖conj (((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) * (UpperHalfPlane.denom g (z w)) ^ (-(k : ℤ)))‖ =
        (realEmb w (γ.det : F₀)) ^ ((k : ℝ) / 2) * ‖(realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ)‖ ^ (-(k : ℤ)) := by
      rw [Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hdet_eq w ▸ hdet_pos w).le _), hdet_eq w, norm_zpow, hden_norm]
    have hberg_c : ‖bergmanFactor1D k (z (σ_inf w)) (g • z w)‖ = (2 * ‖(realEmb w (γ.1 1 0) : ℂ) * conj (z w : ℂ) + (realEmb w (γ.1 1 1) : ℂ)‖ / ‖Z_w w‖) ^ k := by
      rw [bergmanFactor1D, norm_zpow, zpow_neg, zpow_natCast, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hsub_eq w, norm_div, ← inv_pow]
      congr 1; field_simp [norm_ne_zero_iff.mpr (hden_ne w), norm_ne_zero_iff.mpr (hZ_ne w)]
    have him_c : ‖((z w).im : ℂ) ^ k‖ = Real.exp (l w) ^ k := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (UpperHalfPlane.im_pos _).le]; rfl
    rw [quadArchFactor1D, norm_mul, norm_mul, norm_mul, hconst_c, hdet_c, hberg_c, him_c, zpow_neg, zpow_natCast, div_pow, mul_pow, div_pow]
    field_simp [norm_ne_zero_iff.mpr (hZ_ne w), norm_ne_zero_iff.mpr (hden_ne w)]
  have hy_reindex : (∏ w : InfinitePlace F₀, Real.exp (l w) ^ k) = ∏ w : InfinitePlace F₀, (Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w)))) ^ k := by
    have hsqrt_sq (w : InfinitePlace F₀) : (Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w)))) ^ k = (Real.exp (l w) * Real.exp (l (σ_inf w))) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]; congr 1; ring
    simp_rw [hsqrt_sq, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, Finset.prod_mul_distrib]
    rw [Fintype.prod_bijective σ_inf (quadSigmaInfPlace_bijective_QTCD F) (fun x ↦ Real.exp (l (σ_inf x)) ^ ((k : ℝ) / 2))
      (fun w ↦ Real.exp (l w) ^ ((k : ℝ) / 2)) fun _ ↦ rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [← Real.rpow_add (Real.exp_pos _), add_halves, Real.rpow_natCast]
  have hnorm_eq : ‖quadTwistedArch F k γ z‖ = (((k : ℝ) - 1) / (4 * Real.pi)) ^ Fintype.card (InfinitePlace F₀) *
      ∏ w : InfinitePlace F₀, (realEmb w (γ.det : F₀)) ^ ((k : ℝ) / 2) * (2 * Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w))) / ‖Z_w w‖) ^ k := by
    rw [quadTwistedArch_eq_prod F hγ z, norm_prod, Finset.prod_congr rfl fun w _ ↦ hfac_eq w]
    simp_rw [Finset.prod_mul_distrib]; rw [hy_reindex, Finset.prod_const, Finset.card_univ, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; simp_rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ ↦ by rw [← mul_pow, div_mul_eq_mul_div]
  have hplace (w : InfinitePlace F₀) : (2 * Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w))) / ‖Z_w w‖) ^ k ≤ 2 ^ k * ((realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w + l (σ_inf w)) + 2 * realEmb w (γ.det : F₀) +
      (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l (σ_inf w) - l w) * (x w + realEmb w (γ.1 1 1) / realEmb w (γ.1 1 0)) ^ 2 +
      (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w - l (σ_inf w)) * (x (σ_inf w) - realEmb w (γ.1 0 0) / realEmb w (γ.1 1 0)) ^ 2) ^ (-(k : ℝ) / 2) := by
    let a := realEmb w (γ.1 0 0); let b := realEmb w (γ.1 0 1); let c := realEmb w (γ.1 1 0); let dd := realEmb w (γ.1 1 1); let D := realEmb w (γ.det : F₀)
    have hD_eq : a * dd - b * c = D := by simp only [a, b, c, dd, D, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, map_sub, map_mul]
    have hzw_eq : (z w : ℂ) = (x w : ℂ) + Complex.I * (Real.exp (l w) : ℂ) := by apply Complex.ext <;> simp [z, hilbertXT, -Complex.ofReal_exp]
    have hzσ_eq : (z (σ_inf w) : ℂ) = (x (σ_inf w) : ℂ) + Complex.I * (Real.exp (l (σ_inf w)) : ℂ) := by apply Complex.ext <;> simp [z, hilbertXT, -Complex.ofReal_exp]
    have hZ_eq : Z_w w = ((x (σ_inf w) : ℂ) + Complex.I * (Real.exp (l (σ_inf w)) : ℂ)) * ((c : ℂ) * conj ((x w : ℂ) + Complex.I * (Real.exp (l w) : ℂ)) + (dd : ℂ)) -
        ((a : ℂ) * conj ((x w : ℂ) + Complex.I * (Real.exp (l w) : ℂ)) + (b : ℂ)) := by dsimp only [Z_w, a, b, c, dd]; rw [← hzw_eq, ← hzσ_eq]
    have hrat := quadTwisted_shimizu_ratio_sq_le ((map_ne_zero (realEmb w)).mpr hc) hD_eq (hdet_pos w) (Real.exp_pos (l w)) (Real.exp_pos (l (σ_inf w))) (x := x w) (x' := x (σ_inf w))
    dsimp only at hrat; rw [← hZ_eq] at hrat
    let A := c ^ 2 * Real.exp (l w) * Real.exp (l (σ_inf w)) + 2 * D + c ^ 2 * (Real.exp (l (σ_inf w)) / Real.exp (l w)) * (x w + dd / c) ^ 2 +
      c ^ 2 * (Real.exp (l w) / Real.exp (l (σ_inf w))) * (x (σ_inf w) - a / c) ^ 2
    have hA_pos : 0 < A := by have := hdet_pos w; positivity
    have hA_eq : A = (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w + l (σ_inf w)) + 2 * realEmb w (γ.det : F₀) +
        (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l (σ_inf w) - l w) * (x w + realEmb w (γ.1 1 1) / realEmb w (γ.1 1 0)) ^ 2 +
        (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w - l (σ_inf w)) * (x (σ_inf w) - realEmb w (γ.1 0 0) / realEmb w (γ.1 1 0)) ^ 2 := by dsimp only [A, c, dd, a, D]; rw [Real.exp_add, Real.exp_sub, Real.exp_sub, mul_assoc]
    have hk_eq : (2 * Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w))) / ‖Z_w w‖) ^ k = ((2 * Real.sqrt (Real.exp (l w) * Real.exp (l (σ_inf w))) / ‖Z_w w‖) ^ 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have h4_eq : (4 : ℝ) ^ ((k : ℝ) / 2) = 2 ^ k := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [hk_eq, ← hA_eq]; exact (Real.rpow_le_rpow (sq_nonneg _) hrat (by positivity)).trans_eq (by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hA_pos.le), Real.inv_rpow hA_pos.le, ← Real.rpow_neg hA_pos.le, neg_div, h4_eq])
  rw [← ofReal_norm, hnorm_eq]; apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg (Real.rpow_nonneg (hdet_pos w).le _) (pow_nonneg (by positivity) _)) fun w _ ↦ mul_le_mul_of_nonneg_left (hplace w) (Real.rpow_nonneg (hdet_pos w).le _)) (pow_nonneg hconst_nn _)).trans_eq ?_
  have h2pow : (∏ _w : InfinitePlace F₀, (2 : ℝ) ^ k) = 2 ^ (k * Fintype.card (InfinitePlace F₀)) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  let B := fun w : InfinitePlace F₀ ↦ ((realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w + l (σ_inf w)) + 2 * realEmb w (γ.det : F₀) +
    (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l (σ_inf w) - l w) * (x w + realEmb w (γ.1 1 1) / realEmb w (γ.1 1 0)) ^ 2 +
    (realEmb w (γ.1 1 0)) ^ 2 * Real.exp (l w - l (σ_inf w)) * (x (σ_inf w) - realEmb w (γ.1 0 0) / realEmb w (γ.1 1 0)) ^ 2) ^ (-(k : ℝ) / 2)
  rw [show (∏ w : InfinitePlace F₀, (realEmb w (γ.det : F₀)) ^ ((k : ℝ) / 2) * (2 ^ k * B w)) = (∏ _w : InfinitePlace F₀, (2 : ℝ) ^ k) * ∏ w : InfinitePlace F₀, (realEmb w (γ.det : F₀)) ^ ((k : ℝ) / 2) * B w by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ ↦ by ring, h2pow]; ring

/-- Unconditional invariance of `‖quadTwistedTerm F P₀ k φ c γ z‖ₑ` under central units
`a ∈ gl2CenterUnitsIn 𝔫₀` (no `hZ₀` assumption needed). -/
theorem quadTwistedTerm_mul_center_eNorm (P₀ : PolarizationData (quadExtField F d)) {k : ℕ}
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    {γ a : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) (z : HilbertHalfSpace (quadExtField F d)) :
    ‖quadTwistedTerm F P₀ k φ c (γ * a) z‖ₑ = ‖quadTwistedTerm F P₀ k φ c γ z‖ₑ := by
  let F₀ := quadExtField F d; obtain ⟨⟨α, rfl⟩, haK⟩ := ha; let s := Matrix.GeneralLinearGroup.scalar (Fin 2) α
  have hs_pos : s ∈ GL2Plus F₀ := by rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α.ne_zero
  have hs_smul : s • z = z := smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by simp [s, Matrix.GeneralLinearGroup.coe_scalar, mul_comm])) z
  have hs_comm : diagEmb s * componentRep P₀ c = componentRep P₀ c * diagEmb s :=
    Units.ext (Matrix.ext fun i j ↦ by simp [s, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hφ_eq : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb (γ * s) * componentRep P₀ c) =
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) := by
    rw [map_mul, show (quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * (diagEmb γ * diagEmb s) * componentRep P₀ c =
      ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) * diagEmb s by simp only [mul_assoc, hs_comm]]; exact hφ.2.1 _ haK _
  have haut_s : ‖automorphyFactor (k : ℤ) s z‖ = 1 := by
    have h1 := prodIm_smul_eq k hs_pos z; rw [hs_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h1
    have hsq : ‖automorphyFactor (k : ℤ) s z‖ ^ 2 = 1 := by exact_mod_cast mul_right_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr (prod_im_pos z).ne')) (h1.symm.trans (one_mul _).symm)
    nlinarith [norm_nonneg (automorphyFactor (k : ℤ) s z)]
  simpa only [← ofReal_norm] using congrArg ENNReal.ofReal (show ‖quadTwistedTerm F P₀ k φ c (γ * s) z‖ = ‖quadTwistedTerm F P₀ k φ c γ z‖ by
    simp only [quadTwistedTerm, bergmanTranslateTerm, norm_mul, Complex.norm_conj, hφ_eq, mul_smul, automorphyFactor_mul_of_mem (k : ℤ) hγ hs_pos z, hs_smul, haut_s, mul_one])

end Pointwise

/-! ### Twisted finite det, common denominator, and `U_F`-balancing -/

omit [NumberField F] in
private lemma realEmb_comap_eq_QTCD [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (w : InfinitePlace (quadExtField F d)) (a : F) :
    realEmb w (algebraMap F (quadExtField F d) a) = realEmb (w.comap (algebraMap F (quadExtField F d))) a := by
  let τ := w.comap (algebraMap F (quadExtField F d))
  have hreal : τ.embedding = w.embedding.comp (algebraMap F (quadExtField F d)) := by
    change (w.comap (algebraMap F (quadExtField F d))).embedding = _; conv_lhs => rw [← InfinitePlace.mk_embedding w]
    rw [InfinitePlace.comap_mk, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]
  refine Complex.ofReal_injective ?_; change (realEmb w (algebraMap F (quadExtField F d) a) : ℂ) = (realEmb τ a : ℂ)
  unfold realEmb; rw [InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w), InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ), hreal]; rfl

private lemma balance_pow_step_QTCD {ι : Type*} [Fintype ι] {M g : ℕ} (hM : 0 < M) (hg : g ≠ 0)
    {y rEmb : ι → ℝ} (hy_pos : ∀ i, 0 < y i) (hr_pos : ∀ i, 0 < rEmb i) {c Q : ℝ} (hc_pos : 0 < c) (hQ_pos : 0 < Q)
    (hy_prod : ∏ i, y i = Q ^ g) (hbal : ∀ i, c * (∏ j, (y j) ^ (-(1 : ℝ) / M)) ^ (1 / (g : ℝ)) ≤ rEmb i * (y i) ^ (-(1 : ℝ) / M)) :
    ∀ i, (rEmb i ^ M)⁻¹ * y i ≤ (c ^ M)⁻¹ * Q := fun i ↦ by
  have hprod_y₁ : ∏ j, (y j) ^ (-(1 : ℝ) / M) = (∏ j, y j) ^ (-(1 : ℝ) / M) := Finset.univ.induction_on (by simp) fun a t ha ih ↦ by
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ← Real.mul_rpow (hy_pos a).le (Finset.prod_nonneg fun v _ ↦ (hy_pos v).le)]
  have hpow := pow_le_pow_left₀ (mul_pos hc_pos (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy_pos j) _) _)).le (hbal i) M
  have hy₁_pow : ((y i) ^ (-(1 : ℝ) / M)) ^ M = (y i)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy_pos i).le, show -(1 : ℝ) / M * (M : ℝ) = -1 by field_simp [Nat.cast_ne_zero.mpr hM.ne'], Real.rpow_neg_one]
  have hprod_pow : ((∏ j, (y j) ^ (-(1 : ℝ) / M)) ^ (1 / (g : ℝ))) ^ M = Q⁻¹ := by
    rw [hprod_y₁, hy_prod, ← Real.rpow_natCast Q g, ← Real.rpow_natCast _ M, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_neg_one Q]
    congr 1; field_simp [Nat.cast_ne_zero.mpr hM.ne', Nat.cast_ne_zero.mpr hg]
  rw [mul_pow, mul_pow, hy₁_pow, hprod_pow] at hpow
  have hle : c ^ M * y i ≤ rEmb i ^ M * Q :=
    (show c ^ M * y i = c ^ M * Q⁻¹ * (y i * Q) by field_simp [hQ_pos.ne']) ▸
      (mul_le_mul_of_nonneg_right hpow (mul_pos (hy_pos i) hQ_pos).le).trans_eq (by field_simp [(hy_pos i).ne'])
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (pow_pos (hr_pos i) M) (pow_pos hc_pos M)]; linarith

private lemma exists_unit_pow_balance_QTCD {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K] (M : ℕ) (hM : 0 < M) :
    ∃ c_bal : ℝ, 0 < c_bal ∧ ∀ x : K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, ∀ τ : InfinitePlace K,
      |realEmb τ ((((u ^ (2 * M) : (𝓞 K)ˣ) : 𝓞 K) : K)⁻¹ * x)| ≤ c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace K) : ℝ)) := by
  obtain ⟨c, hc_pos, hbal⟩ := exists_totallyPositiveUnit_balance K; refine ⟨(c ^ (2 * M))⁻¹, by positivity, fun x hx ↦ ?_⟩
  let g := Fintype.card (InfinitePlace K); let y : InfinitePlace K → ℝ := fun τ ↦ |realEmb τ x|
  have hy_pos (τ : InfinitePlace K) : 0 < y τ := abs_pos.mpr ((map_ne_zero (realEmb τ)).mpr hx)
  obtain ⟨u, hu, hu_bal⟩ := hbal (fun τ ↦ (y τ) ^ (-(1 : ℝ) / ((2 * M : ℕ) : ℝ))) fun τ ↦ Real.rpow_pos_of_pos (hy_pos τ) _
  have hu_pos (τ : InfinitePlace K) : 0 < realEmb τ ((u : 𝓞 K) : K) := (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu)) τ (IsTotallyReal.isReal τ)
  let Q := |(Algebra.norm ℚ x : ℝ)| ^ (1 / (g : ℝ)); have hprod_y : ∏ v : InfinitePlace K, y v = |(Algebra.norm ℚ x : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (hprod_y ▸ Finset.prod_pos fun v _ ↦ hy_pos v) _
  have hy_prod : ∏ v, y v = Q ^ g := by rw [hprod_y, ← Real.rpow_natCast Q g, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.rpow_one]
  refine ⟨u, fun τ ↦ ?_⟩
  have hstep := balance_pow_step_QTCD (show 0 < 2 * M by positivity) Fintype.card_pos.ne' hy_pos hu_pos hc_pos hQ_pos hy_prod hu_bal τ
  rwa [map_mul, map_inv₀, abs_mul, abs_inv, show realEmb τ (((u ^ (2 * M) : (𝓞 K)ˣ) : 𝓞 K) : K) = (realEmb τ ((u : 𝓞 K) : K)) ^ (2 * M) by simp, abs_of_pos (pow_pos (hu_pos τ) _)]

private lemma exists_unit_pair_balance_QTCD [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (N₂ : ℕ) (hN₂ : 0 < N₂) :
    ∃ c_bal_F : ℝ, 0 < c_bal_F ∧ ∀ x : quadExtField F d, x ≠ 0 →
      ∃ u : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((u : 𝓞 F) : F)) ∧ ((u : 𝓞 F) - 1 ∈ Ideal.span {(N₂ : 𝓞 F)}) ∧
        ∀ τ : InfinitePlace F,
          |realEmb (quadPlaceSection F d τ) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x) *
            realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x)| ≤
            c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let F₀ := quadExtField F d; let s := quadPlaceSection F d; let σ_inf := quadSigmaInfPlace F d; let ePair := quadPlacePairEquiv F h2 hσ
  let I : Ideal (𝓞 F) := Ideal.span {(N₂ : 𝓞 F)}
  have hI0 : I ≠ ⊥ := fun h ↦ hN₂.ne' (by exact_mod_cast (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)) : (N₂ : 𝓞 F) = 0))
  have : Finite (𝓞 F ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0; have : Finite (𝓞 F ⧸ I)ˣ := Finite.of_injective _ Units.val_injective
  let _ : Fintype (𝓞 F ⧸ I)ˣ := Fintype.ofFinite _; let m : ℕ := Fintype.card (𝓞 F ⧸ I)ˣ; have hm_pos : 0 < m := Fintype.card_pos; let K : ℕ := 8 * m; have hK_pos : 0 < K := by positivity
  obtain ⟨c, hc_pos, hbal⟩ := exists_totallyPositiveUnit_balance F; refine ⟨(c ^ K)⁻¹, by positivity, fun x hx ↦ ?_⟩
  let g := Fintype.card (InfinitePlace F); let y : InfinitePlace F → ℝ := fun τ ↦ |realEmb (s τ) x * realEmb (σ_inf (s τ)) x|
  have hy_pos (τ : InfinitePlace F) : 0 < y τ := abs_pos.mpr (mul_ne_zero ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hx))
  obtain ⟨v, hv_tp, hv_bal⟩ := hbal (fun τ ↦ (y τ) ^ (-(1 : ℝ) / K)) fun τ ↦ Real.rpow_pos_of_pos (hy_pos τ) _
  let u : (𝓞 F)ˣ := v ^ (2 * m); have hv_pos (τ : InfinitePlace F) : 0 < realEmb τ ((v : 𝓞 F) : F) := NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hv_tp) τ (IsTotallyReal.isReal τ)
  refine ⟨u, fun τ ↦ by simpa [u] using pow_pos (hv_pos τ) (2 * m), ?_, fun τ ↦ ?_⟩
  · have h1 := congrArg (fun z : (𝓞 F ⧸ I)ˣ ↦ (z : 𝓞 F ⧸ I)) (pow_card_eq_one (G := (𝓞 F ⧸ I)ˣ) (x := Units.map (Ideal.Quotient.mk I).toMonoidHom v))
    exact Ideal.Quotient.eq.mp (by rw [show u = (v ^ m) ^ 2 by dsimp [u]; rw [← pow_mul, mul_comm m 2], Units.val_pow_eq_pow_val, map_pow,
      show Ideal.Quotient.mk I ((v ^ m : (𝓞 F)ˣ) : 𝓞 F) = 1 by rw [Units.val_pow_eq_pow_val, map_pow]; exact h1, one_pow, map_one])
  · have hprod_y : ∏ τ' : InfinitePlace F, y τ' = |(Algebra.norm ℚ x : ℝ)| := by
      rw [← prod_realEmb_eq_norm, Finset.abs_prod, ← ePair.prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ' _ ↦ by dsimp only [y, ePair, s, σ_inf]; simp [abs_mul]
    let Q := |(Algebra.norm ℚ x : ℝ)| ^ (1 / (g : ℝ)); have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (hprod_y ▸ Finset.prod_pos fun w _ ↦ hy_pos w) _
    have hy_prod : ∏ τ', y τ' = Q ^ g := by rw [hprod_y, ← Real.rpow_natCast Q g, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.rpow_one]
    have hstep := balance_pow_step_QTCD hK_pos Fintype.card_pos.ne' hy_pos hv_pos hc_pos hQ_pos hy_prod hv_bal τ
    have hs_emb : realEmb (s τ) (algebraMap F F₀ ((u : 𝓞 F) : F)) = realEmb τ ((u : 𝓞 F) : F) := by rw [realEmb_comap_eq_QTCD F, comap_quadPlaceSection]
    have hσ_emb : realEmb (σ_inf (s τ)) (algebraMap F F₀ ((u : 𝓞 F) : F)) = realEmb τ ((u : 𝓞 F) : F) := by rw [realEmb_comap_eq_QTCD F, comap_quadSigmaInfPlace, comap_quadPlaceSection]
    have hu_emb : realEmb τ ((u : 𝓞 F) : F) = (realEmb τ ((v : 𝓞 F) : F)) ^ (2 * m) := by simp [u]
    rwa [show |realEmb (s τ) ((algebraMap F F₀ ((u : 𝓞 F) : F))⁻¹ ^ 2 * x) * realEmb (σ_inf (s τ)) ((algebraMap F F₀ ((u : 𝓞 F) : F))⁻¹ ^ 2 * x)| = ((realEmb τ ((v : 𝓞 F) : F)) ^ K)⁻¹ * y τ by
      rw [map_mul, map_mul, map_pow, map_pow, map_inv₀, map_inv₀, hs_emb, hσ_emb,
        show ((realEmb τ ((u : 𝓞 F) : F))⁻¹ ^ 2 * realEmb (s τ) x) * ((realEmb τ ((u : 𝓞 F) : F))⁻¹ ^ 2 * realEmb (σ_inf (s τ)) x) =
          ((realEmb τ ((u : 𝓞 F) : F)) ^ 4)⁻¹ * (realEmb (s τ) x * realEmb (σ_inf (s τ)) x) by ring,
        abs_mul, abs_inv, abs_of_pos (pow_pos (by rw [hu_emb]; exact pow_pos (hv_pos τ) _) 4), hu_emb, ← pow_mul, show 2 * m * 4 = K by ring]]

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_mul_mat_isIntegral_QTCD {K : Type*} [Field K] [NumberField K] (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i j : Fin 2, IsIntegral ℤ ((D : K) * M i j) := by
  have h1 (i j : Fin 2) : ∃ D : ℕ, D ≠ 0 ∧ IsIntegral ℤ ((D : K) * M i j) := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (M i j); let I : Ideal (𝓞 K) := Ideal.span {(b : 𝓞 K)}
    have hI0 : I ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero hb (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I); have hbK : ((b : 𝓞 K) : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
    refine ⟨Ideal.absNorm I, Ideal.absNorm_eq_zero_iff.not.mpr hI0, ?_⟩
    rw [show (Ideal.absNorm I : K) * M i j = ((q * a : 𝓞 K) : K) by rw [← hab, show (Ideal.absNorm I : K) = ((Ideal.absNorm I : 𝓞 K) : K) by norm_cast, hq]; push_cast [RingOfIntegers.coe_eq_algebraMap]; field_simp [hbK]]; exact (q * a).2
  choose d hd_ne hd_int using h1
  refine ⟨∏ i : Fin 2, ∏ j : Fin 2, d i j, Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne i j, fun i j ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i ↦ ∏ j, d i j) (Finset.mem_univ i); obtain ⟨q', hq'⟩ := Finset.dvd_prod_of_mem (d i) (Finset.mem_univ j)
  rw [show (∏ i, ∏ j, d i j) = q * q' * d i j by rw [hq, hq']; ring, Nat.cast_mul, mul_assoc]; exact IsIntegral.mul (isIntegral_natCast (q * q')) (hd_int i j)

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_mul_fracIdeal_isIntegral_QTCD {K : Type*} [Field K] [NumberField K] (I : FractionalIdeal (𝓞 K)⁰ K) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x ∈ I, IsIntegral ℤ ((D : K) * x) := by
  let J : Ideal (𝓞 K) := Ideal.span {(I.den : 𝓞 K)}; have hJ0 : J ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero I.den.2 (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J)
  refine ⟨Ideal.absNorm J, Ideal.absNorm_eq_zero_iff.not.mpr hJ0, fun x hx ↦ ?_⟩
  obtain ⟨r, -, hr⟩ := show I.den • x ∈ Submodule.map (Algebra.linearMap (𝓞 K) K) I.num by rw [← FractionalIdeal.den_mul_self_eq_num I]; exact ⟨x, hx, rfl⟩
  have hr' : ((I.den : 𝓞 K) : K) * x = (r : K) := by simpa [Algebra.smul_def, Submonoid.smul_def] using hr.symm
  rw [show (Ideal.absNorm J : K) * x = ((q * r : 𝓞 K) : K) by rw [show (Ideal.absNorm J : K) = ((Ideal.absNorm J : 𝓞 K) : K) by norm_cast, hq]; push_cast [RingOfIntegers.coe_eq_algebraMap]; rw [mul_comm ((I.den : 𝓞 K) : K), mul_assoc, hr', mul_comm]]; exact (q * r).2

omit [NumberField F] in
private lemma isIntegral_mat_mul_QTCD {K : Type*} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (hA : ∀ i j, IsIntegral ℤ (A i j)) (hB : ∀ i j, IsIntegral ℤ (B i j)) : ∀ i j, IsIntegral ℤ ((A * B) i j) := fun i j ↦
  show IsIntegral ℤ (∑ k : Fin 2, A i k * B k j) from IsIntegral.sum _ fun k _ ↦ IsIntegral.mul (hA i k) (hB k j)

/-- Twisted finite determinant set `F_D`, common denominator `N₀ ≠ 0` for
`(quadSigmaGL2 F d σ_κ * γ * σ_κ⁻¹) * a`, and `U_F`-balancing constant `c_bal_F > 0`
for `|x_{s τ} x_{σ s τ}|`. -/
theorem exists_quadTwisted_finite_det_denom [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)} (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) {N₂ : ℕ} (hN₂ : 0 < N₂) :
    ∃ (F_D : Finset {D : quadExtField F d // NumberField.IsTotallyPositive D}) (N₀ : ℕ) (c_bal_F : ℝ), N₀ ≠ 0 ∧ 0 < c_bal_F ∧
      (∀ γ : GL (Fin 2) (quadExtField F d), γ ∈ GL2Plus (quadExtField F d) →
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) ≠ 0 →
        let M := quadSigmaGL2 F d σ_κ * γ * σ_κ⁻¹
        ∃ a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫), ∃ hpos : NumberField.IsTotallyPositive ((M * a).det : quadExtField F d),
          ⟨((M * a).det : quadExtField F d), hpos⟩ ∈ F_D ∧ (∀ i j : Fin 2, IsIntegral ℤ ((N₀ : quadExtField F d) * (M * a).1 i j)) ∧
            IsIntegral ℤ ((N₀ : quadExtField F d) ^ 2 * ((M * a).det : quadExtField F d))) ∧
      (∀ x : quadExtField F d, x ≠ 0 → ∃ u : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((u : 𝓞 F) : F)) ∧ ((u : 𝓞 F) - 1 ∈ Ideal.span {(N₂ : 𝓞 F)}) ∧
        ∀ τ : InfinitePlace F, |realEmb (quadPlaceSection F d τ) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x) *
          realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) ((algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ ^ 2 * x)| ≤
          c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; let g_c := componentRep P₀ c
  obtain ⟨N, hN_pos, hN_mem⟩ := scalar_pow_mem_gl2CenterUnitsIn (F := F₀) 𝔫₀
  obtain ⟨c₁, _, hbal₁⟩ := exists_unit_pow_balance_QTCD (K := F₀) N hN_pos
  obtain ⟨c_bal_F, hc_bal_pos, hbal_F⟩ := exists_unit_pair_balance_QTCD F h2 hσ N₂ hN₂
  have hS_U_fin : Set.Finite {x : F₀ | IsIntegral ℤ x ∧ ∀ w : InfinitePlace F₀, |realEmb w x| ≤ c₁} := by
    refine (NumberField.Embeddings.finite_of_norm_le F₀ ℂ c₁).subset fun x hx ↦ ⟨hx.1, fun ψ ↦ ?_⟩
    let w := InfinitePlace.mk ψ; rw [← InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal ψ)]
    change ‖w.embedding x‖ ≤ c₁; rw [← show (realEmb w x : ℂ) = w.embedding x from InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) x, Complex.norm_real, Real.norm_eq_abs]; exact hx.2 w
  let S_U := hS_U_fin.toFinset
  let f : GL2PlusQuot 𝔫₀ → GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀ := fun y ↦ QuotientGroup.mk ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb y.out.1 * g_c)
  let S_K := hφ.2.2.toFinset.filter fun r ↦ ∃ y : GL2PlusQuot 𝔫₀, f y = r; choose y_r hy_r using fun r : S_K ↦ (Finset.mem_filter.mp r.2).2
  let F_D : Finset {D : F₀ // NumberField.IsTotallyPositive D} := ((S_K.attach ×ˢ S_U).image fun p ↦ ((quadSigmaGL2 F d σ_κ * (y_r p.1).out.1 * σ_κ⁻¹).det : F₀) * p.2).subtype (fun D ↦ NumberField.IsTotallyPositive D)
  obtain ⟨D_σ, hD_σ_ne, hD_σ_int⟩ := exists_nat_mul_mat_isIntegral_QTCD σ_κ.1; obtain ⟨D_σinv, hD_σinv_ne, hD_σinv_int⟩ := exists_nat_mul_mat_isIntegral_QTCD σ_κ⁻¹.1
  choose d_rep hd_rep_ne hd_rep_int using fun r : S_K ↦ exists_nat_mul_mat_isIntegral_QTCD (quadSigmaGL2 F d σ_κ * (y_r r).out.1 * σ_κ⁻¹).1
  obtain ⟨d_per, hd_per_ne, hd_per_int⟩ := exists_nat_mul_fracIdeal_isIntegral_QTCD (periodIdeal P₀ c : FractionalIdeal (𝓞 F₀)⁰ F₀)
  obtain ⟨d_bot, hd_bot_ne, hd_bot_int⟩ := exists_nat_mul_fracIdeal_isIntegral_QTCD (((periodIdeal P₀ c)⁻¹ : FractionalIdeal (𝓞 F₀)⁰ F₀) * (𝔫₀.1 : FractionalIdeal (𝓞 F₀)⁰ F₀))
  let D_rep := ∏ r : S_K, d_rep r; let N₀ := D_rep * D_σ * D_σinv * d_per * d_bot
  have hN₀_ne : N₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hd_rep_ne r) hD_σ_ne) hD_σinv_ne) hd_per_ne) hd_bot_ne
  refine ⟨F_D, N₀, c_bal_F, hN₀_ne, hc_bal_pos, fun γ hγ hφγ ↦ ?_, hbal_F⟩
  intro M; let y : GL2PlusQuot 𝔫₀ := QuotientGroup.mk ⟨γ, hγ⟩; obtain ⟨a₀, ha₀_out⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫₀).subgroupOf (GL2Plus F₀)) ⟨γ, hγ⟩
  have hy_out_eq : y.out.1 = γ * a₀.1.1 := congrArg Subtype.val ha₀_out
  obtain ⟨⟨α₀, hα₀⟩, ha₀K⟩ := a₀.2; have ha₀K' : diagEmb a₀.1.1 ∈ K1 𝔫₀ := ha₀K
  have ha₀_comm : diagEmb a₀.1.1 * g_c = g_c * diagEmb a₀.1.1 := by have ha₀_eq : a₀.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α₀ := hα₀.symm; rw [ha₀_eq]; exact Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, mul_comm])
  have hφy : φ ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb y.out.1 * g_c) ≠ 0 := by
    rw [hy_out_eq, map_mul, show (quadSigmaGL2Adele F d g_c)⁻¹ * (diagEmb γ * diagEmb a₀.1.1) * g_c = ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ * g_c) * diagEmb a₀.1.1 by simp only [mul_assoc, ha₀_comm], hφ.2.1 _ ha₀K']; exact hφγ
  have hr_mem : f y ∈ S_K := Finset.mem_filter.mpr ⟨hφ.2.2.mem_toFinset.mpr <| by
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫₀) ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb y.out.1 * g_c); change (f y).out = _ at hk₀; simpa [hk₀, hφ.2.1 k₀ k₀.2] using hφy, y, rfl⟩
  let r : S_K := ⟨f y, hr_mem⟩; let γ₀ : GL2Plus F₀ := (y_r r).out; let δ : GL (Fin 2) F₀ := γ₀.1⁻¹ * γ
  have hδ_pos : δ ∈ GL2Plus F₀ := (GL2Plus F₀).mul_mem ((GL2Plus F₀).inv_mem γ₀.2) hγ
  have hδ_mem : δ ∈ Gamma P₀ 𝔫₀ c := by
    refine ⟨hδ_pos, ?_⟩
    have hconj_eq : g_c⁻¹ * diagEmb δ * g_c = ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ₀.1 * g_c)⁻¹ * ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ * g_c) := by
      rw [show diagEmb δ = (diagEmb γ₀.1)⁻¹ * diagEmb γ by simp only [δ, map_mul, map_inv], mul_inv_rev, mul_inv_rev, inv_inv]; group
    have hq_eq : QuotientGroup.mk (s := K1 𝔫₀) ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ₀.1 * g_c) = QuotientGroup.mk ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ * g_c) := by
      have hinv : (diagEmb a₀.1.1)⁻¹ ∈ K1 𝔫₀ := (K1 𝔫₀).inv_mem ha₀K'
      have hy_eq : QuotientGroup.mk (s := K1 𝔫₀) ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb y.out.1 * g_c) = QuotientGroup.mk ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ * g_c) := by
        rw [hy_out_eq, map_mul, show (quadSigmaGL2Adele F d g_c)⁻¹ * (diagEmb γ * diagEmb a₀.1.1) * g_c = ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ * g_c) * diagEmb a₀.1.1 by simp only [mul_assoc, ha₀_comm]]
        exact QuotientGroup.eq.mpr (by rw [mul_inv_rev, inv_mul_cancel_right]; exact hinv)
      exact (hy_r r).trans hy_eq
    refine ⟨_, hconj_eq ▸ QuotientGroup.eq.mp hq_eq, ?_⟩; rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; dsimp only [g_c]; group
  obtain ⟨_, hδ00, hδ01, hδ10, hδ11, _, ε, hε⟩ := (mem_Gamma_iff P₀ 𝔫₀ c).mp hδ_mem
  obtain ⟨u, hu⟩ := hbal₁ ((ε : 𝓞 F₀) : F₀) (by exact_mod_cast ε.ne_zero)
  let u' : (𝓞 F₀)ˣ := u⁻¹; let α_a : F₀ˣ := Units.map (algebraMap (𝓞 F₀) F₀).toMonoidHom (u' ^ N); let a : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.scalar (Fin 2) α_a
  have ha_mem : a ∈ gl2CenterUnitsIn 𝔫₀ := hN_mem u'
  have ha_pos : a ∈ GL2Plus F₀ := by rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α_a.ne_zero
  have hpos : NumberField.IsTotallyPositive ((M * a).det : F₀) := mem_GL2Plus_iff.mp ((GL2Plus F₀).mul_mem ((GL2Plus F₀).mul_mem ((GL2Plus F₀).mul_mem (quadSigmaGL2_mem_GL2Plus F hσ_κ) hγ) ((GL2Plus F₀).inv_mem hσ_κ)) ha_pos)
  refine ⟨a, ha_mem, hpos, ?_, ?_⟩
  · let ε' : F₀ := (((u' ^ (2 * N) : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) * ((ε : 𝓞 F₀) : F₀)
    have hε'_norm : |(Algebra.norm ℚ ((ε : 𝓞 F₀) : F₀) : ℝ)| = 1 := by
      have h2' : |Algebra.norm ℤ (ε : 𝓞 F₀)| = 1 := by rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
      rw [← Algebra.coe_norm_int (ε : 𝓞 F₀), Rat.cast_intCast, ← Int.cast_abs, h2', Int.cast_one]
    have hε'_mem : ε' ∈ S_U := by rw [Set.Finite.mem_toFinset]; exact ⟨(u' ^ (2 * N) * ε : 𝓞 F₀).2, fun w ↦ by simpa [ε', u', inv_pow, hε'_norm] using hu w⟩
    have hdet_eq : ((M * a).det : F₀) = ((quadSigmaGL2 F d σ_κ * γ₀.1 * σ_κ⁻¹).det : F₀) * ε' := by
      simp only [M, Units.val_mul, map_mul, map_inv, show γ = γ₀.1 * δ by simp [δ],
        show (δ.det : F₀) = ((ε : 𝓞 F₀) : F₀) by simpa [δ] using congrArg Units.val hε.symm,
        show (a.det : F₀) = (((u' ^ (2 * N) : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) by simp [a, α_a, Matrix.GeneralLinearGroup.det_scalar, pow_mul, sq], ε']; ring
    exact Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨(⟨r, r.2⟩, ε'), Finset.mem_product.mpr ⟨Finset.mem_univ _, hε'_mem⟩, hdet_eq.symm⟩)
  · have h_rep : ∀ i' j', IsIntegral ℤ ((D_rep : F₀) * (quadSigmaGL2 F d σ_κ * γ₀.1 * σ_κ⁻¹).1 i' j') := fun i' j' ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d_rep (Finset.mem_univ r); rw [show D_rep = q * d_rep r by dsimp only [D_rep]; rw [hq]; ring, Nat.cast_mul, mul_assoc]
      exact IsIntegral.mul (isIntegral_natCast q) (hd_rep_int r i' j')
    have h_δ : ∀ i' j', IsIntegral ℤ (((d_per * d_bot : ℕ) : F₀) * δ.1 i' j') := fun i' j' ↦ by
      rw [Nat.cast_mul]; fin_cases i' <;> fin_cases j'
      · exact IsIntegral.mul ((isIntegral_natCast d_per).mul (isIntegral_natCast d_bot)) (((FractionalIdeal.mem_one_iff (𝓞 F₀)⁰).mp hδ00).elim fun z hz ↦ hz ▸ z.2)
      · rw [mul_comm (d_per : F₀), mul_assoc]; exact IsIntegral.mul (isIntegral_natCast d_bot) (hd_per_int _ hδ01)
      · rw [mul_assoc]; exact IsIntegral.mul (isIntegral_natCast d_per) (hd_bot_int _ hδ10)
      · exact IsIntegral.mul ((isIntegral_natCast d_per).mul (isIntegral_natCast d_bot)) (((FractionalIdeal.mem_one_iff (𝓞 F₀)⁰).mp hδ11).elim fun z hz ↦ hz ▸ z.2)
    have hu'N : IsIntegral ℤ (α_a : F₀) := ((u' ^ N : (𝓞 F₀)ˣ) : 𝓞 F₀).2
    have ha_int : ∀ i' j', IsIntegral ℤ (a.1 i' j') := fun i' j' ↦ by fin_cases i' <;> fin_cases j' <;> simp only [a, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] <;> first | exact hu'N | exact isIntegral_zero
    have hmat_eq : (N₀ : F₀) • (M * a).1 = ((D_rep : F₀) • (quadSigmaGL2 F d σ_κ * γ₀.1 * σ_κ⁻¹).1) * ((D_σ : F₀) • σ_κ.1) * (((d_per * d_bot : ℕ) : F₀) • δ.1) * ((D_σinv : F₀) • σ_κ⁻¹.1) * a.1 := by
      rw [show M * a = (quadSigmaGL2 F d σ_κ * γ₀.1 * σ_κ⁻¹) * σ_κ * δ * σ_κ⁻¹ * a by simp only [M, δ]; group]
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, N₀]; congr 1; push_cast; ring
    have h_entry : ∀ i' j' : Fin 2, IsIntegral ℤ ((N₀ : F₀) * (M * a).1 i' j') := fun i' j' ↦ by
      rw [show (N₀ : F₀) * (M * a).1 i' j' = ((N₀ : F₀) • (M * a).1) i' j' from rfl, hmat_eq]
      exact isIntegral_mat_mul_QTCD (isIntegral_mat_mul_QTCD (isIntegral_mat_mul_QTCD (isIntegral_mat_mul_QTCD h_rep hD_σ_int) h_δ) hD_σinv_int) ha_int i' j'
    refine ⟨h_entry, ?_⟩
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, show (N₀ : F₀) ^ 2 * ((M * a).1 0 0 * (M * a).1 1 1 - (M * a).1 0 1 * (M * a).1 1 0) =
      ((N₀ : F₀) * (M * a).1 0 0) * ((N₀ : F₀) * (M * a).1 1 1) - ((N₀ : F₀) * (M * a).1 0 1) * ((N₀ : F₀) * (M * a).1 1 0) by ring]
    exact ((h_entry 0 0).mul (h_entry 1 1)).sub ((h_entry 0 1).mul (h_entry 1 0))

end Lib.HilbertGalois
