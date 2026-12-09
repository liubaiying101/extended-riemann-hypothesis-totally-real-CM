module

public import Lib.HilbertModularForms.Eisenstein.Analytic.XiIntegralEval
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.TricomiBracket
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous

/-!
# Kummer–Laplace integral bridge for `kummerUBracket` and `xiPlusCont`

Establishes DLMF 13.4.4 (Laplace integral representation of Tricomi's `U(a, b, x)` via
`Complex.kummerUBracket`, DLMF 13.2.42) and deduces `xiPlusCont_eq_kummerUBracket`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Lib.HilbertModularForms

private lemma mul_cpow_eq {z : ℂ} (hz : z ≠ 0) {p q : ℂ} (h : 1 + p = q) : z * z ^ p = z ^ q := by
  rw [← h, cpow_add _ _ hz, cpow_one]

private lemma hasDerivAt_add_cpow {lam v : ℝ} (h : 0 < lam + v) (s : ℂ) :
    HasDerivAt (fun t : ℝ => ((lam + t : ℝ) : ℂ) ^ s) (s * ((lam + v : ℝ) : ℂ) ^ (s - 1)) v := by
  have hd : HasDerivAt (fun z : ℂ => ((lam : ℂ) + z) ^ s) (s * ((lam : ℂ) + v) ^ (s - 1)) (v : ℂ) := by
    simpa using ((hasDerivAt_id (v : ℂ)).const_add (lam : ℂ)).cpow_const (by simpa [ofReal_add] using ofReal_mem_slitPlane.mpr h)
  simpa [ofReal_add] using hd.comp_ofReal

private lemma integrableOn_exp_rpow_add {c lam p q : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hp : -1 < p) :
    IntegrableOn (fun u : ℝ => Real.exp (-c * u) * u ^ p * (lam + u) ^ q) (Ioi 0) := by
  have h0 (r : ℝ) (hr : -1 < r) : IntegrableOn (fun u : ℝ => Real.exp (-c * u) * u ^ r) (Ioi 0) := by
    refine (((integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t) * t ^ r) 0 hc).mpr
      (by simpa [mul_zero, add_sub_cancel_right] using Real.GammaIntegral_convergent (by linarith : 0 < r + 1))).const_mul
      (c ^ (-r))).congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    dsimp only; rw [Real.mul_rpow hc.le (mem_Ioi.mp hu).le, show c ^ (-r) * (Real.exp (-(c * u)) * (c ^ r * u ^ r)) =
      (c ^ (-r) * c ^ r) * (Real.exp (-c * u) * u ^ r) by rw [neg_mul]; ring, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  by_cases hq : q ≤ 0
  · refine ((h0 p hp).const_mul (lam ^ q)).mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 < u := hu; rw [Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam (by linarith : lam ≤ lam + u) hq) (by positivity : 0 ≤ Real.exp (-c * u) * u ^ p)]
  · have hqp : 0 < q := not_le.mp hq
    refine (((h0 p hp).const_mul ((2 * lam) ^ q)).add ((h0 (p + q) (by linarith)).const_mul ((2 : ℝ) ^ q))).mono'
      (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 < u := hu; rw [Real.norm_of_nonneg (by positivity)]
    have hle : (lam + u) ^ q ≤ (2 * lam) ^ q + (2 : ℝ) ^ q * u ^ q := by
      rcases le_total u lam with h | h
      · linarith [Real.rpow_le_rpow (by linarith) (by linarith : lam + u ≤ 2 * lam) hqp.le, show (0 : ℝ) ≤ (2 : ℝ) ^ q * u ^ q by positivity]
      · linarith [(Real.rpow_le_rpow (by linarith) (by linarith : lam + u ≤ 2 * u) hqp.le).trans_eq (Real.mul_rpow (by norm_num) hu0.le), Real.rpow_nonneg (by linarith : 0 ≤ 2 * lam) q]
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.exp (-c * u) * u ^ p)
    change _ ≤ _ + (2 : ℝ) ^ q * (Real.exp (-c * u) * u ^ (p + q)); rw [Real.rpow_add hu0]; linarith

private lemma integrableOn_exp_cpow_add {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {α β : ℂ} (hα : -1 < α.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-(c : ℂ) * (u : ℂ)) * (u : ℂ) ^ α * ((lam + u : ℝ) : ℂ) ^ β) (Ioi 0) :=
  (integrableOn_exp_rpow_add hc hlam hα (q := β.re)).mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
    rw [mem_Ioi] at hu; rw [norm_mul, norm_mul, Complex.norm_exp,
      norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < lam + u)]; simp [mul_re])

private lemma integral_ibp_exp_cpow {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {α β : ℂ} (hα : 0 < α.re) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ α * (β * ((lam + v : ℝ) : ℂ) ^ (β - 1) - (c : ℂ) * ((lam + v : ℝ) : ℂ) ^ β) *
        Complex.exp (-(c : ℂ) * (v : ℂ)) =
    -α * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (α - 1) * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(c : ℂ) * (v : ℂ)) := by
  let F : ℝ → ℂ := fun v => (v : ℂ) ^ α * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(c : ℂ) * (v : ℂ))
  let F₁ : ℝ → ℂ := fun v => α * ((v : ℂ) ^ (α - 1) * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(c : ℂ) * (v : ℂ)))
  let F₂ : ℝ → ℂ := fun v => (v : ℂ) ^ α * (β * ((lam + v : ℝ) : ℂ) ^ (β - 1) - (c : ℂ) * ((lam + v : ℝ) : ℂ) ^ β) * Complex.exp (-(c : ℂ) * (v : ℂ))
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (((continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) hα).comp_continuousWithinAt continuous_ofReal.continuousWithinAt).mul
      (hasDerivAt_add_cpow (by linarith) β).continuousAt.continuousWithinAt).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousWithinAt
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt F (F₁ v + F₂ v) v := fun v hv => by
    convert ((by simpa [zero_add] using hasDerivAt_add_cpow (lam := 0) (by simpa using hv) α :
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ α) (α * (v : ℂ) ^ (α - 1)) v).mul
      (hasDerivAt_add_cpow (lam := lam) (by linarith [mem_Ioi.mp hv]) β)).mul
      (by simpa [mul_comm] using (((hasDerivAt_id (v : ℂ)).const_mul (-(c : ℂ))).cexp).comp_ofReal :
        HasDerivAt (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ))) (-(c : ℂ) * Complex.exp (-(c : ℂ) * (v : ℂ))) v) using 1
    simp only [Pi.mul_apply, F₁, F₂]; ring
  have hF : IntegrableOn F (Ioi 0) := (integrableOn_exp_cpow_add hc hlam (α := α) (β := β) (by linarith)).congr (.of_forall fun _ => by simp only [F]; ring)
  have hint1 : IntegrableOn F₁ (Ioi 0) := ((integrableOn_exp_cpow_add hc hlam (α := α - 1) (β := β) (by simp [hα])).const_mul α).congr (.of_forall fun _ => by simp only [F₁]; ring)
  have hint2 : IntegrableOn F₂ (Ioi 0) := (((integrableOn_exp_cpow_add hc hlam (α := α) (β := β - 1) (by linarith)).const_mul β).sub
    ((integrableOn_exp_cpow_add hc hlam (α := α) (β := β) (by linarith)).const_mul (c : ℂ))).congr (.of_forall fun _ => by simp only [F₂, Pi.sub_apply]; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.add hint2) (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv (hint1.add hint2) hF)
  rw [show F 0 = 0 by simp [F, Complex.zero_cpow (fun h => by simp [h] at hα : α ≠ 0)], sub_zero, integral_add hint1 hint2,
    show ∫ v in Ioi (0 : ℝ), F₁ v = α * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (α - 1) * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(c : ℂ) * (v : ℂ)) from integral_const_mul α _] at hftc
  linear_combination hftc

private lemma integral_scaled_laplace {lam : ℝ} (hlam : 0 < lam) (α β : ℂ) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (α - 1) * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(v : ℂ)) =
    (lam : ℂ) ^ (α + β) * ∫ u in Ioi (0 : ℝ), Complex.exp (-(lam : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) * ((1 + u : ℝ) : ℂ) ^ β := by
  have hsub := integral_comp_mul_left_Ioi' (fun v : ℝ => (v : ℂ) ^ (α - 1) * ((lam + v : ℝ) : ℂ) ^ β * Complex.exp (-(v : ℂ))) 0 hlam
  rw [mul_zero] at hsub; rw [← hsub, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hlam0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  rw [ofReal_mul, ofReal_mul_cpow hlam.le, show lam + lam * u = lam * (1 + u) by ring, ofReal_mul, ofReal_mul_cpow hlam.le, ← neg_mul]
  have h3 : (lam : ℂ) * (lam : ℂ) ^ (α - 1) * (lam : ℂ) ^ β = (lam : ℂ) ^ (α + β) := by
    rw [mul_cpow_eq hlam0 (by ring : 1 + (α - 1) = α), ← cpow_add _ _ hlam0]
  linear_combination (Complex.exp (-(lam : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) * ((1 + u : ℝ) : ℂ) ^ β) * h3

private def laplaceInt (a b : ℂ) (x : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)

private lemma hasDerivAt_laplaceInt {a b : ℂ} {x : ℝ} (ha : 0 < a.re) (hx : 0 < x) :
    HasDerivAt (laplaceInt a b) (-laplaceInt (a + 1) (b + 1) x) x :=
  (show ∫ u in Ioi (0 : ℝ), -(Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ a * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)) =
      -laplaceInt (a + 1) (b + 1) x by rw [laplaceInt, ← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp) ▸
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun t u => Complex.exp (-(t : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1))
    (F' := fun t u => -(Complex.exp (-(t : ℂ) * (u : ℂ)) * (u : ℂ) ^ a * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)))
    (bound := fun u => Real.exp (-(x / 2) * u) * u ^ a.re * (1 + u) ^ (b.re - a.re - 1))
    (Ioi_mem_nhds (half_lt_self hx)) (.of_forall fun _ => by fun_prop) (integrableOn_exp_cpow_add hx zero_lt_one (by simp [ha])) (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu t ht => by
      rw [mem_Ioi] at hu ht; simp only [norm_neg, norm_mul, Complex.norm_exp, mul_re, neg_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + u), sub_re, one_re]; gcongr)
    (integrableOn_exp_rpow_add (half_pos hx) zero_lt_one (by linarith))
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * (u : ℂ))) (-(u : ℂ) * Complex.exp (-(t : ℂ) * (u : ℂ))) t := by
        simpa [mul_comm] using (((hasDerivAt_id (t : ℂ)).neg.mul_const (u : ℂ)).cexp).comp_ofReal
      convert (h1.mul_const ((u : ℂ) ^ (a - 1))).mul_const (((1 + u : ℝ) : ℂ) ^ (b - a - 1)) using 1
      linear_combination (Complex.exp (-(t : ℂ) * (u : ℂ)) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)) *
        mul_cpow_eq (ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne') (by ring : 1 + (a - 1) = a))).2

private lemma laplaceInt_ode {a b : ℂ} {x : ℝ} (ha : 0 < a.re) (hx : 0 < x) :
    (x : ℂ) * laplaceInt (a + 2) (b + 2) x + (b - (x : ℂ)) * (-laplaceInt (a + 1) (b + 1) x) - a * laplaceInt a b x = 0 := by
  have hibp := integral_ibp_exp_cpow hx zero_lt_one ha (β := b - a)
  have h1eq : laplaceInt (a + 1) (b + 1) x = ∫ u in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ a * ((1 + u : ℝ) : ℂ) ^ (b - a - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp
  have h2eq : laplaceInt (a + 2) (b + 2) x = ∫ u in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a + 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [show a + 2 - 1 = a + 1 by ring]
  have hp1 (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) := mul_cpow_eq (ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hv] : (1 + v : ℝ) ≠ 0)) (by ring : 1 + (b - a - 1) = b - a)
  have hL : ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ a * ((b - a) * ((1 + v : ℝ) : ℂ) ^ (b - a - 1) - (x : ℂ) * ((1 + v : ℝ) : ℂ) ^ (b - a)) *
      Complex.exp (-(x : ℂ) * (v : ℂ)) = (b - a - (x : ℂ)) * laplaceInt (a + 1) (b + 1) x - (x : ℂ) * laplaceInt (a + 2) (b + 2) x := by
    rw [h1eq, h2eq, ← integral_const_mul, ← integral_const_mul, ← integral_sub
      ((integrableOn_exp_cpow_add hx zero_lt_one (α := a) (β := b - a - 1) (by linarith)).const_mul _)
      ((integrableOn_exp_cpow_add hx zero_lt_one (α := a + 1) (β := b - a - 1) (by simp; linarith)).const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv => by
      rw [← hp1 v hv, ← mul_cpow_eq (ofReal_ne_zero.mpr (mem_Ioi.mp hv).ne') (by ring : 1 + a = a + 1), ofReal_add, ofReal_one]; ring
  have hR : ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (a - 1) * ((1 + v : ℝ) : ℂ) ^ (b - a) * Complex.exp (-(x : ℂ) * (v : ℂ)) =
      laplaceInt a b x + laplaceInt (a + 1) (b + 1) x := by
    rw [laplaceInt, h1eq, ← integral_add (integrableOn_exp_cpow_add hx zero_lt_one (α := a - 1) (β := b - a - 1) (by simp [ha]))
      (integrableOn_exp_cpow_add hx zero_lt_one (α := a) (β := b - a - 1) (by linarith))]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv => by
      rw [← hp1 v hv, ← mul_cpow_eq (ofReal_ne_zero.mpr (mem_Ioi.mp hv).ne') (by ring : 1 + (a - 1) = a), ofReal_add, ofReal_one]; ring
  rw [hL, hR] at hibp; linear_combination -hibp

private def IsKummerSol (a b : ℂ) (f f' : ℝ → ℂ) : Prop :=
  ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x ∧ ∃ f'', HasDerivAt f' f'' x ∧ (x : ℂ) * f'' + (b - (x : ℂ)) * f' x - a * f x = 0

private lemma wronskian_eq {a b cf cf' cg cg' : ℂ} {f f' g g' : ℝ → ℂ} (hf : IsKummerSol a b f f') (hg : IsKummerSol a b g g')
    (h1 : Tendsto f (𝓝[>] 0) (𝓝 cf)) (h2 : Tendsto (fun t : ℝ => (t : ℂ) ^ b * f' t) (𝓝[>] 0) (𝓝 cf'))
    (h3 : Tendsto g (𝓝[>] 0) (𝓝 cg)) (h4 : Tendsto (fun t : ℝ => (t : ℂ) ^ b * g' t) (𝓝[>] 0) (𝓝 cg')) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ b * Complex.exp (-(x : ℂ)) * (f x * g' x - f' x * g x) = cf * cg' - cf' * cg := by
  let W : ℝ → ℂ := fun t => (t : ℂ) ^ b * Complex.exp (-(t : ℂ)) * (f t * g' t - f' t * g t)
  have hW' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt W 0 t := fun t ht => by
    obtain ⟨hft, f'', hf't, hf0⟩ := hf t ht; obtain ⟨hgt, g'', hg't, hg0⟩ := hg t ht
    have h1d : HasDerivAt (fun s : ℝ => (s : ℂ) ^ b) (b * (t : ℂ) ^ (b - 1)) t := by simpa [zero_add] using hasDerivAt_add_cpow (lam := 0) (by simpa using ht) b
    have h2d : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by simpa using ((hasDerivAt_id (t : ℂ)).neg.cexp).comp_ofReal
    convert (h1d.mul h2d).mul ((hft.mul hg't).sub (hf't.mul hgt)) using 1; simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination (t : ℂ) ^ (b - 1) * Complex.exp (-(t : ℂ)) * (g t * hf0 - f t * hg0) +
      Complex.exp (-(t : ℂ)) * (f t * g'' - f'' * g t - (f t * g' t - f' t * g t)) *
        mul_cpow_eq (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne') (by ring : 1 + (b - 1) = b)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy =>
      (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun t ht => (hW' t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hW' t ht).deriv) hy hx).symm))
    (by
      have hexp : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ))) (𝓝[>] 0) (𝓝 1) := by simpa using ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-(t : ℂ))).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hexp.mul ((h1.mul h4).sub (h2.mul h3))).congr fun t => by simp only [W]; ring)

private lemma tendsto_laplaceInt_zero {a b : ℂ} (ha : 0 < a.re) (hb1 : b.re < 1) :
    Tendsto (laplaceInt a b) (𝓝[>] 0) (𝓝 (Complex.Gamma a * Complex.Gamma (1 - b) / Complex.Gamma (a - b + 1))) := by
  let φ : ℝ → ℝ := fun s => s⁻¹ - 1
  have himg : φ '' Ioo 0 1 = Ioi 0 := by
    ext u; constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; exact sub_pos.mpr ((one_lt_inv₀ hs0).mpr hs1)
    · intro hu; have hu0 : 0 < u := hu; exact ⟨(1 + u)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, by simp [φ]⟩
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-(s ^ 2)⁻¹) (Ioo 0 1) s := fun s hs => ((hasDerivAt_inv hs.1.ne').sub_const 1).hasDerivWithinAt
  have hinj : InjOn φ (Ioo 0 1) := fun _ _ _ _ h => inv_injective (sub_left_inj.mp h)
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, |-(s ^ 2)⁻¹| • ((φ s : ℂ) ^ (a - 1) * ((1 + φ s : ℝ) : ℂ) ^ (b - a - 1)) =
      (s : ℂ) ^ (1 - b - 1) * (1 - (s : ℂ)) ^ (a - 1) := fun s hs => by
    have hs0 : 0 < s := hs.1; have h1s : 0 < 1 - s := by linarith [hs.2]
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
    have hinv (z : ℂ) : ((s⁻¹ : ℝ) : ℂ) ^ z = (s : ℂ) ^ (-z) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero hs0.ne')), cpow_def_of_ne_zero hsc,
        ← ofReal_log (inv_nonneg.mpr hs0.le), Real.log_inv, ofReal_neg, ← ofReal_log hs0.le]; congr 1; ring
    have hcomb : (s : ℂ) ^ (-2 : ℂ) * (s : ℂ) ^ (-(a - 1)) * (s : ℂ) ^ (-(b - a - 1)) = (s : ℂ) ^ (1 - b - 1) := by
      rw [← cpow_add _ _ hsc, ← cpow_add _ _ hsc]; congr 1; ring
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0)), Complex.real_smul, show φ s = (1 - s) * s⁻¹ by dsimp [φ]; field_simp [hs0.ne'],
      show 1 + (1 - s) * s⁻¹ = s⁻¹ by field_simp [hs0.ne']; ring, ofReal_mul, ofReal_mul_cpow h1s.le, hinv, hinv, ofReal_sub, ofReal_one,
      show (((s ^ 2)⁻¹ : ℝ) : ℂ) = (s : ℂ) ^ (-2 : ℂ) by rw [ofReal_inv, ofReal_pow, show (-2 : ℂ) = -(2 : ℂ) by rfl, cpow_neg, cpow_two]]
    linear_combination (1 - (s : ℂ)) ^ (a - 1) * hcomb
  have htend : Tendsto (laplaceInt a b) (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1))) :=
    tendsto_integral_filter_of_dominated_convergence (fun u => ‖(u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)‖) (.of_forall fun _ => by fun_prop)
      (eventually_nhdsWithin_of_forall fun x hx => (ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
        rw [mul_assoc, norm_mul, Complex.norm_exp, show (-(x : ℂ) * (u : ℂ)).re = -x * u by simp]
        have hx0 : 0 < x := hx; have hu0 : 0 < u := hu
        simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (norm_nonneg ((u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1))))
      (show IntegrableOn (fun u : ℝ => (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1)) (Ioi (0 : ℝ)) from by
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
        exact (((Complex.betaIntegral_convergent (by simpa using hb1 : 0 < (1 - b).re) ha).1).mono_set Ioo_subset_Ioc_self).congr
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hpt s hs).symm)).norm
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ => by
        have h1 : Tendsto (fun x : ℝ => Complex.exp (-(x : ℂ) * (u : ℂ))) (𝓝[>] 0) (𝓝 1) := by
          simpa using ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) * (u : ℂ))).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.mul_const _).mul_const _)
  rwa [show ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1) = Complex.betaIntegral a (1 - b) by
      rw [← Complex.betaIntegral_symm, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
        Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]; exact setIntegral_congr_fun measurableSet_Ioo hpt,
    show Complex.betaIntegral a (1 - b) = Complex.Gamma a * Complex.Gamma (1 - b) / Complex.Gamma (a - b + 1) by
      rw [eq_div_iff (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)), mul_comm, show a - b + 1 = a + (1 - b) by ring,
        Complex.Gamma_mul_Gamma_eq_betaIntegral ha (by simpa using hb1 : 0 < (1 - b).re)]] at htend

private lemma tendsto_cpow_mul_laplaceInt_deriv_zero {a b : ℂ} (ha : 0 < a.re) (hb0 : 0 < b.re) (hb1 : b.re < 1) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ b * (-laplaceInt (a + 1) (b + 1) x)) (𝓝[>] 0) (𝓝 (-Complex.Gamma b)) := by
  refine (Tendsto.neg (f := fun x : ℝ => ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ a * ((x + v : ℝ) : ℂ) ^ (b - a - 1) * Complex.exp (-(v : ℂ))) ?_).congr'
    (eventually_nhdsWithin_of_forall fun x hx => by
      have hs := integral_scaled_laplace hx (a + 1) (b - a - 1); rw [show a + 1 + (b - a - 1) = b by ring, add_sub_cancel_right] at hs
      dsimp only; rw [mul_neg, hs, laplaceInt]; congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun x v => (v : ℂ) ^ a * ((x + v : ℝ) : ℂ) ^ (b - a - 1) * Complex.exp (-(v : ℂ)))
    (f := fun v => (v : ℂ) ^ (b - 1) * Complex.exp (-(v : ℂ))) (fun v => Real.exp (-v) * v ^ (b.re - 1)) (.of_forall fun _ => by fun_prop)
    (eventually_nhdsWithin_of_forall fun x hx => (ae_restrict_mem measurableSet_Ioi).mono fun v hv => by
      have hx0 : 0 < x := hx; have hv0 : 0 < v := hv
      rw [norm_mul, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hv0, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x + v)]
      simp only [neg_re, ofReal_re, sub_re, one_re]
      calc v ^ a.re * (x + v) ^ (b.re - a.re - 1) * Real.exp (-v)
          ≤ v ^ a.re * v ^ (b.re - a.re - 1) * Real.exp (-v) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by linarith)) (Real.rpow_nonneg hv0.le _)) (Real.exp_pos _).le
        _ = Real.exp (-v) * v ^ (b.re - 1) := by rw [← Real.rpow_add hv0, mul_comm]; congr 2; ring)
    (Real.GammaIntegral_convergent hb0) ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => by
      have hv0 : 0 < v := hv
      have hlim : Tendsto (fun x : ℝ => ((x + v : ℝ) : ℂ) ^ (b - a - 1)) (𝓝[>] 0) (𝓝 ((v : ℂ) ^ (b - a - 1))) := by
        simpa [add_comm] using (hasDerivAt_add_cpow (lam := v) (v := 0) (by linarith) (b - a - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [show (v : ℂ) ^ a * (v : ℂ) ^ (b - a - 1) = (v : ℂ) ^ (b - 1) by rw [← cpow_add _ _ (ofReal_ne_zero.mpr hv0.ne')]; congr 1; ring]
        using (hlim.const_mul ((v : ℂ) ^ a)).mul_const (Complex.exp (-(v : ℂ))))
  rwa [show ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (b - 1) * Complex.exp (-(v : ℂ)) = Complex.Gamma b by
    rw [Complex.Gamma_eq_integral hb0, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]] at ht

private lemma kummerUBracket_eq_laplace_strip {a b : ℂ} {x : ℝ} (ha : 0 < a.re) (hb0 : 0 < b.re) (hb1 : b.re < 1) (hx : 0 < x) :
    Complex.sin ((Real.pi : ℂ) * b) / (Real.pi : ℂ) * ((Complex.Gamma a)⁻¹ * laplaceInt a b x) =
      Complex.kummerUBracket a b (Complex.log (x : ℂ)) := by
  let u₁ : ℝ → ℂ := fun t => Complex.regularizedHGFun {a} {b} (t : ℂ); let u₁' : ℝ → ℂ := fun t => a * Complex.regularizedHGFun {a + 1} {b + 1} (t : ℂ)
  let G : ℂ → ℂ := Complex.regularizedHGFun {a - b + 1} {2 - b}; let G' : ℂ → ℂ := fun z => (a - b + 1) * Complex.regularizedHGFun {a - b + 2} {3 - b} z
  let u₂ : ℝ → ℂ := fun t => (t : ℂ) ^ (1 - b) * G (t : ℂ); let u₂' : ℝ → ℂ := fun t => (1 - b) * (t : ℂ) ^ (-b) * G (t : ℂ) + (t : ℂ) ^ (1 - b) * G' (t : ℂ)
  have hu₁ : IsKummerSol a b u₁ u₁' := fun t _ => by
    refine ⟨(Complex.hasDerivAt_regularizedHGFun_singleton a b (t : ℂ)).comp_ofReal, _, ((Complex.hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) (t : ℂ)).const_mul a).comp_ofReal, ?_⟩
    have h := Complex.regularizedHGFun_singleton_ode a b (t : ℂ)
    rw [Function.iterate_succ_apply', Function.iterate_one, Complex.deriv_regularizedHGFun_singleton, ((Complex.hasDerivAt_regularizedHGFun_singleton (a + 1) (b + 1) (t : ℂ)).const_mul a).deriv] at h; exact h
  have hG : ∀ z, HasDerivAt G (G' z) z := fun z => by simpa only [G, G', show a - b + 1 + 1 = a - b + 2 by ring, show 2 - b + 1 = 3 - b by ring] using Complex.hasDerivAt_regularizedHGFun_singleton (a - b + 1) (2 - b) z
  have hu₂ : IsKummerSol a b u₂ u₂' := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    have hp1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (1 - b)) ((1 - b) * (t : ℂ) ^ (-b)) t := by simpa [zero_add, show 1 - b - 1 = -b by ring] using hasDerivAt_add_cpow (lam := 0) (by simpa using ht) (1 - b)
    have hp2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (-b)) ((-b) * (t : ℂ) ^ (-b - 1)) t := by simpa [zero_add] using hasDerivAt_add_cpow (lam := 0) (by simpa using ht) (-b)
    have hG' := (Complex.hasDerivAt_regularizedHGFun_singleton (a - b + 2) (3 - b) (t : ℂ)).const_mul (a - b + 1)
    refine ⟨hp1.mul (hG (t : ℂ)).comp_ofReal, _, ((hp2.const_mul (1 - b)).mul (hG (t : ℂ)).comp_ofReal).add (hp1.mul hG'.comp_ofReal), ?_⟩
    have h := Complex.regularizedHGFun_singleton_ode (a - b + 1) (2 - b) (t : ℂ)
    rw [Function.iterate_succ_apply', Function.iterate_one, show deriv (Complex.regularizedHGFun {a - b + 1} {2 - b}) = G' from funext fun z => (hG z).deriv, hG'.deriv] at h
    simp only [u₂, u₂', G, G'] at h ⊢
    linear_combination (t : ℂ) ^ (1 - b) * h + (1 - b) * (-b) * G (t : ℂ) * mul_cpow_eq ht0 (by ring : 1 + (-b - 1) = -b) + (1 - b) * (2 * G' (t : ℂ) - G (t : ℂ)) * mul_cpow_eq ht0 (by ring : 1 + (-b) = 1 - b)
  have hL : IsKummerSol a b (laplaceInt a b) (fun t => -laplaceInt (a + 1) (b + 1) t) := fun t ht =>
    ⟨hasDerivAt_laplaceInt ha ht, laplaceInt (a + 2) (b + 2) t, by convert (hasDerivAt_laplaceInt (a := a + 1) (b := b + 1) (by simp; linarith) ht).neg using 1; simp [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring], laplaceInt_ode ha ht⟩
  have hcpow0 (c : ℂ) (hc : 0 < c.re) : Tendsto (fun t : ℝ => (t : ℂ) ^ c) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Complex.zero_cpow (fun h => by simp [h] at hc : c ≠ 0)] using
      ((continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) hc).comp (continuous_ofReal.continuousAt (x := (0 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
  have hreg0 (α β : ℂ) : Tendsto (fun t : ℝ => Complex.regularizedHGFun {α} {β} (t : ℂ)) (𝓝[>] 0) (𝓝 (Complex.Gamma β)⁻¹) := by
    simpa [Function.comp_def, Complex.regularizedHGFun_zero] using
      (((Complex.differentiable_regularizedHGFun_of_card_le (a := {α}) (b := {β}) (by simp)).continuous.comp continuous_ofReal).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htb_u₁' : Tendsto (fun t : ℝ => (t : ℂ) ^ b * u₁' t) (𝓝[>] 0) (𝓝 0) := by simpa using (hcpow0 b hb0).mul ((hreg0 (a + 1) (b + 1)).const_mul a)
  have hu₂0 : Tendsto u₂ (𝓝[>] 0) (𝓝 0) := by simpa using (hcpow0 (1 - b) (by simp [hb1])).mul (hreg0 (a - b + 1) (2 - b))
  have htb_u₂' : Tendsto (fun t : ℝ => (t : ℂ) ^ b * u₂' t) (𝓝[>] 0) (𝓝 (Complex.Gamma (1 - b))⁻¹) := by
    have h1b : 1 - b ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
    have hlim := ((hreg0 (a - b + 1) (2 - b)).const_mul (1 - b)).add
      (((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul ((hreg0 (a - b + 2) (3 - b)).const_mul (a - b + 1)))
    rw [ofReal_zero, zero_mul, add_zero, show (1 - b) * (Complex.Gamma (2 - b))⁻¹ = (Complex.Gamma (1 - b))⁻¹ by
      rw [show 2 - b = (1 - b) + 1 by ring, Complex.Gamma_add_one _ h1b, mul_inv]; field_simp] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    have hp1 : (t : ℂ) ^ b * (t : ℂ) ^ (-b) = 1 := by rw [← cpow_add _ _ ht0, add_neg_cancel, cpow_zero]
    have hp2 : (t : ℂ) ^ b * (t : ℂ) ^ (1 - b) = (t : ℂ) := by rw [← cpow_add _ _ ht0, add_sub_cancel, cpow_one]
    simp only [u₂', G, G']; linear_combination -((1 - b) * G (t : ℂ)) * hp1 - G' (t : ℂ) * hp2
  have hW12 := wronskian_eq hu₁ hu₂ (hreg0 a b) htb_u₁' hu₂0 htb_u₂' hx
  have hWL2 := wronskian_eq hL hu₂ (tendsto_laplaceInt_zero ha hb1) (tendsto_cpow_mul_laplaceInt_deriv_zero ha hb0 hb1) hu₂0 htb_u₂' hx
  have hW1L := wronskian_eq hu₁ hL (hreg0 a b) htb_u₁' (tendsto_laplaceInt_zero ha hb1) (tendsto_cpow_mul_laplaceInt_deriv_zero ha hb0 hb1) hx
  have hGa := Complex.Gamma_ne_zero_of_re_pos ha; have hGb := Complex.Gamma_ne_zero_of_re_pos hb0
  have hG1b := Complex.Gamma_ne_zero_of_re_pos (by simp [hb1] : 0 < (1 - b).re); have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hcr := congr_arg ((x : ℂ) ^ b * Complex.exp (-(x : ℂ)) * ·)
    (show (u₁ x * u₂' x - u₁' x * u₂ x) * laplaceInt a b x = (laplaceInt a b x * u₂' x - (-laplaceInt (a + 1) (b + 1) x) * u₂ x) * u₁ x +
      (u₁ x * (-laplaceInt (a + 1) (b + 1) x) - u₁' x * laplaceInt a b x) * u₂ x by ring)
  simp only [mul_add, ← mul_assoc, hW12, hWL2, hW1L, mul_zero, zero_mul, sub_zero, show (Complex.Gamma b)⁻¹ * (Complex.Gamma (1 - b))⁻¹ =
    Complex.sin ((Real.pi : ℂ) * b) / (Real.pi : ℂ) by rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]] at hcr
  rw [Complex.kummerUBracket_def, Complex.exp_log hx0, show Complex.exp ((1 - b) * Complex.log (x : ℂ)) = (x : ℂ) ^ (1 - b) by rw [Complex.cpow_def_of_ne_zero hx0, mul_comm]]
  have hmul := congr_arg ((Complex.Gamma a)⁻¹ * ·) hcr
  change Complex.sin ((Real.pi : ℂ) * b) / (Real.pi : ℂ) * ((Complex.Gamma a)⁻¹ * laplaceInt a b x) = u₁ x / Complex.Gamma (a - b + 1) - u₂ x / Complex.Gamma a
  field_simp [hGa, hGb, hG1b] at hmul ⊢; linear_combination hmul

private lemma differentiable_laplaceInt_right {a : ℂ} {x : ℝ} (ha : 0 < a.re) (hx : 0 < x) :
    Differentiable ℂ (fun b => laplaceInt a b x) := fun b₀ =>
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun b u => Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (b - a - 1))
    (F' := fun b u => Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a - 1) * (((1 + u : ℝ) : ℂ) ^ (b - a - 1) * Complex.log ((1 + u : ℝ) : ℂ)))
    (bound := fun u => Real.exp (-x * u) * u ^ a.re * (1 + u) ^ (b₀.re - a.re)) (Metric.ball_mem_nhds b₀ zero_lt_one)
    (.of_forall fun _ => by fun_prop) (integrableOn_exp_cpow_add hx zero_lt_one (by simp [ha])) (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu b hb => by
      rw [mem_Ioi] at hu
      have hbre : b.re ≤ b₀.re + 1 := by have := (Complex.abs_re_le_norm (b - b₀)).trans_lt (by rwa [← dist_eq_norm]); rw [sub_re, abs_lt] at this; linarith
      have hlog : ‖Complex.log ((1 + u : ℝ) : ℂ)‖ ≤ u := by
        rw [← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 + u), Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + u)]
      simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + u) (by linarith : b.re - a.re - 1 ≤ b₀.re - a.re))
        hlog (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ Real.exp (-x * u) * u ^ (a.re - 1))
      linarith [show Real.exp (-x * u) * u ^ (a.re - 1) * ((1 + u) ^ (b₀.re - a.re) * u) = Real.exp (-x * u) * u ^ a.re * (1 + u) ^ (b₀.re - a.re) by
        rw [show Real.exp (-x * u) * u ^ (a.re - 1) * ((1 + u) ^ (b₀.re - a.re) * u) = Real.exp (-x * u) * (u ^ (a.re - 1) * u) * (1 + u) ^ (b₀.re - a.re) by ring,
          ← Real.rpow_add_one hu.ne', sub_add_cancel]])
    (integrableOn_exp_rpow_add hx zero_lt_one (by linarith))
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu b _ => by
      have hd : HasDerivAt (fun z : ℂ => ((1 + u : ℝ) : ℂ) ^ (z - a - 1)) (((1 + u : ℝ) : ℂ) ^ (b - a - 1) * Complex.log ((1 + u : ℝ) : ℂ)) b := by
        simpa using (((hasDerivAt_id b).sub_const a).sub_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hu] : (1 + u : ℝ) ≠ 0)))
      exact hd.const_mul _)).2.differentiableAt

/-- DLMF 13.4.4 Laplace integral for Tricomi's confluent hypergeometric function
`U(a, b, x) = (π / sin πb) kummerUBracket a b (log x)` (`Re a > 0, x > 0, b ∉ ℤ`). -/
theorem kummerUBracket_eq_laplace_integral {a b : ℂ} {x : ℝ} (ha : 0 < a.re) (hx : 0 < x)
    (hni : ∀ n : ℤ, b ≠ n) :
    ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * b)) *
        Complex.kummerUBracket a b (Complex.log (x : ℂ)) =
      (Complex.Gamma a)⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          Complex.exp (-(x : ℂ) * (u : ℂ)) * (u : ℂ) ^ (a - 1) *
            ((1 + u : ℝ) : ℂ) ^ (b - a - 1) := by
  have heq : Complex.sin ((Real.pi : ℂ) * b) / (Real.pi : ℂ) * ((Complex.Gamma a)⁻¹ * laplaceInt a b x) = Complex.kummerUBracket a b (Complex.log (x : ℂ)) :=
    (analyticOnNhd_univ_iff_differentiable.mpr <| ((Complex.differentiable_sin.comp (differentiable_id.const_mul _)).div_const _).mul
      ((differentiable_laplaceInt_right ha hx).const_mul _)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_univ_iff_differentiable.mpr <| (differentiable_const a).kummerUBracket differentiable_id (differentiable_const _))
      isPreconnected_univ (mem_univ _) (by
        filter_upwards [Metric.ball_mem_nhds ((1 / 2 : ℝ) : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
        have hre := (Complex.abs_re_le_norm (z - ((1 / 2 : ℝ) : ℂ))).trans_lt (by rwa [← dist_eq_norm])
        rw [sub_re, ofReal_re, abs_lt] at hre; exact kummerUBracket_eq_laplace_strip ha (b := z) (by linarith) (by linarith) hx) (mem_univ b)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin ((Real.pi : ℂ) * b) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h; exact hni n (mul_left_cancel₀ hpi (by rw [hn, mul_comm]))
  rw [← heq, laplaceInt]; field_simp [hsin, hpi]

/-- Explicit Tricomi/Whittaker representation of `xiPlusCont` via `Complex.kummerUBracket`. -/
theorem xiPlusCont_eq_kummerUBracket {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    {s : ℂ} (hs : 0 < s.re) (hni : ∀ n : ℤ, (k : ℂ) + 2 * s ≠ n) :
    xiPlusCont k s y t =
      (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) /
        Complex.Gamma ((k : ℂ) + s) *
      Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) * ((t : ℂ) ^ ((k : ℂ) + 2 * s - 1)) *
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((k : ℂ) + 2 * s))) *
      Complex.kummerUBracket s ((k : ℂ) + 2 * s) (Complex.log ((4 * Real.pi * t * y : ℝ) : ℂ)) := by
  have _ := hk; set lam : ℝ := 4 * Real.pi * t * y
  have hlam : 0 < lam := by positivity
  have h4py : 0 < 4 * Real.pi * y := by positivity
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hibp := integral_ibp_exp_cpow zero_lt_one hlam hs (β := (k : ℂ) + s - 1); have hsc := integral_scaled_laplace hlam s ((k : ℂ) + s - 1)
  have hkl := kummerUBracket_eq_laplace_integral hs hlam hni
  have hpow : ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * (lam : ℂ) ^ ((k : ℂ) + 2 * s - 1) = (t : ℂ) ^ ((k : ℂ) + 2 * s - 1) := by
    rw [show (lam : ℂ) = ((4 * Real.pi * y : ℝ) : ℂ) * (t : ℂ) by dsimp [lam]; push_cast; ring, ofReal_mul_cpow h4py.le, ← mul_assoc,
      ← cpow_add _ _ (ofReal_ne_zero.mpr h4py.ne'), show (1 - (k : ℂ) - 2 * s) + ((k : ℂ) + 2 * s - 1) = 0 by ring, cpow_zero, one_mul]
  simp only [show (k : ℂ) + s - 1 - 1 = (k : ℂ) + s - 2 by ring, ofReal_one, one_mul, neg_mul] at hibp
  rw [show s + ((k : ℂ) + s - 1) = (k : ℂ) + 2 * s - 1 by ring] at hsc; rw [show (k : ℂ) + 2 * s - s - 1 = (k : ℂ) + s - 1 by ring] at hkl
  rw [xiPlusCont]; dsimp only; rw [hibp, hsc, Complex.Gamma_add_one _ hs0, mul_inv, show -(s⁻¹ * (Complex.Gamma s)⁻¹) *
    -(s * ((lam : ℂ) ^ ((k : ℂ) + 2 * s - 1) * ∫ u in Ioi (0 : ℝ), Complex.exp (-(lam : ℂ) * (u : ℂ)) * (u : ℂ) ^ (s - 1) * ((1 + u : ℝ) : ℂ) ^ ((k : ℂ) + s - 1))) =
    (lam : ℂ) ^ ((k : ℂ) + 2 * s - 1) * (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((k : ℂ) + 2 * s))) *
      Complex.kummerUBracket s ((k : ℂ) + 2 * s) (Complex.log (lam : ℂ))) by rw [hkl]; field_simp [hs0]]
  linear_combination (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) / Complex.Gamma ((k : ℂ) + s) *
    Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) * (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((k : ℂ) + 2 * s))) * Complex.kummerUBracket s ((k : ℂ) + 2 * s) (Complex.log (lam : ℂ))) * hpow

end Lib.HilbertModularForms
