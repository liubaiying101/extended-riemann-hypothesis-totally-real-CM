module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaSeries
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Lemma

/-!
# Degree-1 Hermite–Gaussian Poisson Summation Foundations

Derives first `z`-derivative Poisson identities by differentiating
`fractionalIdeal_gaussian_poisson` and `rmThetaAb_e21_poisson1` along rational shifts `a + t * v`
(`t : ℚ`, `v : F`), extending to `t ∈ (-1, 1)` by density of `ℚ` in `ℝ`, and extracting each place
`w₀ : InfinitePlace F` via linear independence of real embeddings (`linearIndependent_monoidHom`).

Exports:
- `rmThetaAbDeriv`: `∑' x : 𝓞 F, (x_{w₀} + a_{w₀}) * rmThetaTerm e n τ a b x`.
- `eq_zero_of_sum_realEmb_eq_zero`: linear independence of `realEmb w : F → ℂ`.
- `summable_real_gaussian_lattice` & `summable_linear_mul_gaussian`: uniform dominating bounds.
- `fractionalIdeal_hermite1_poisson`: degree-1 Poisson summation on any fractional ideal `J`.
- `rmThetaAbDeriv_e21_poisson1`: first Poisson step for `rmThetaAbDeriv` at `E₂₁(c) • τ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section HermitePoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Degree-1 Hermite theta series `∑' x : 𝓞 F, (x_{w₀} + a_{w₀}) * rmThetaTerm e n τ a b x`. -/
def rmThetaAbDeriv (e : F) (n : ℕ) (a b : F) (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) : ℂ :=
  ∑' x : 𝓞 F, (realEmb w₀ ((x : F) + a) : ℂ) *
    rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x

/-- Linear independence of the complexified real embeddings `v ↦ (realEmb w v : ℂ)`. -/
lemma eq_zero_of_sum_realEmb_eq_zero {c : InfinitePlace F → ℂ}
    (h : ∀ v : F, ∑ w : InfinitePlace F, (realEmb w v : ℂ) * c w = 0) :
    ∀ w : InfinitePlace F, c w = 0 := by
  let emb (w : InfinitePlace F) : F →* ℂ := (Complex.ofRealHom.comp (realEmb w)).toMonoidHom
  have hinj : Function.Injective emb := by
    intro w₁ w₂ heq
    have hw : w₁.embedding = w₂.embedding := by
      ext v
      have h1 : (w₁.embedding v) = (realEmb w₁ v : ℂ) :=
        (Complex.conj_eq_iff_re.mp
          (RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal w₁)) v)).symm
      have h2 : (w₂.embedding v) = (realEmb w₂ v : ℂ) :=
        (Complex.conj_eq_iff_re.mp
          (RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal w₂)) v)).symm
      exact h1.trans ((DFunLike.congr_fun heq v).trans h2.symm)
    rw [← NumberField.InfinitePlace.mk_embedding w₁, ← NumberField.InfinitePlace.mk_embedding w₂, hw]
  have hli : LinearIndependent ℂ (fun w : InfinitePlace F ↦ (emb w : F → ℂ)) :=
    (linearIndependent_monoidHom F ℂ).comp emb hinj
  refine Fintype.linearIndependent_iff.mp hli c (funext fun v ↦ ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, emb,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
    mul_comm (c _)] using h v

/-- If two functions `f, g : ℝ → ℂ` are differentiable on `(-1, 1)` and agree on `ℚ`, then their
derivatives at `0` agree. -/
lemma deriv_zero_eq_of_rat_eq {f g : ℝ → ℂ} {f' g' : ℂ}
    (hf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (deriv f t) t)
    (hg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (deriv g t) t)
    (hf0 : HasDerivAt f f' 0) (hg0 : HasDerivAt g g' 0)
    (hrat : ∀ q : ℚ, f (q : ℝ) = g (q : ℝ)) : f' = g' := by
  have heq_on : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, f t = g t := by
    intro t ht
    obtain ⟨u, hu_mem, hu⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast t)
    have hft : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f t)) := (hf t ht).continuousAt.tendsto.comp hu
    have hgt : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g t)) := (hg t ht).continuousAt.tendsto.comp hu
    exact tendsto_nhds_unique hft (hgt.congr fun k ↦ by
      obtain ⟨q, hq⟩ := hu_mem k; rw [← hq]; exact (hrat q).symm)
  have hfeq : f =ᶠ[𝓝 (0 : ℝ)] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (-1) 1, isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, heq_on⟩
  exact (hf0.congr_of_eventuallyEq hfeq.symm).unique hg0

/-- Elementary 1D bound: for `δ > 0`, `C ≥ 0`, `r : ℝ`,
`(1 + |r|) * exp (-δ * r^2 + C * |r|) ≤ exp ((C + 1)^2 / (2 * δ)) * exp (-(δ / 2) * r^2)`. -/
lemma one_add_abs_mul_exp_quad_le {δ C : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (1 + |r|) * Real.exp (-δ * r ^ 2 + C * |r|) ≤
      Real.exp ((C + 1) ^ 2 / (2 * δ)) * Real.exp (-(δ / 2) * r ^ 2) := by
  have h1 : 1 + |r| ≤ Real.exp |r| := by linarith [Real.add_one_le_exp |r|]
  calc (1 + |r|) * Real.exp (-δ * r ^ 2 + C * |r|)
      ≤ Real.exp |r| * Real.exp (-δ * r ^ 2 + C * |r|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (|r| + (-δ * r ^ 2 + C * |r|)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C + 1) ^ 2 / (2 * δ) + -(δ / 2) * r ^ 2) := Real.exp_le_exp.mpr <| by
        have hsq : 0 ≤ (δ * |r| - (C + 1)) ^ 2 := sq_nonneg _
        have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
        refine sub_nonneg.mp ?_
        rw [show (C + 1) ^ 2 / (2 * δ) + -(δ / 2) * r ^ 2 - (|r| + (-δ * r ^ 2 + C * |r|)) =
            (δ * |r| - (C + 1)) ^ 2 / (2 * δ) by
          rw [← hr2]; field_simp [hδ.ne']; ring]
        exact div_nonneg hsq (by positivity)
    _ = _ := Real.exp_add _ _

/-- Summability of a positive real Gaussian on any fractional ideal `J`. -/
lemma summable_real_gaussian_lattice (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {δ : InfinitePlace F → ℝ} (hδ : ∀ w, 0 < δ w) :
    Summable (fun z : (J : Submodule (𝓞 F) F) ↦
      Real.exp (-∑ w : InfinitePlace F, δ w * (realEmb w (z : F)) ^ 2)) := by
  let A : InfinitePlace F → ℂ := fun w ↦ Complex.I * ((δ w / Real.pi : ℝ) : ℂ)
  have hA (w : InfinitePlace F) : 0 < (-Complex.I * A w).re := by
    simp only [A, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_re]
    exact div_pos (hδ w) Real.pi_pos
  have hs := (summable_dual_gaussian J hA (fun _ ↦ 0)).norm
  refine hs.congr fun z ↦ ?_
  have heq : Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (z : F) : ℂ) ^ 2 * A w + 0 * (realEmb w (z : F) : ℂ)) =
      ((-∑ w : InfinitePlace F, δ w * (realEmb w (z : F)) ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [A, zero_mul, add_zero, Complex.ofReal_div]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; rw [Complex.I_sq]; ring
  rw [heq, Complex.norm_exp, Complex.ofReal_re]

/-- Summability of a linear-times-Gaussian series on any fractional ideal `J`, uniformly bounded
for `|t| ≤ 1` in the shift `a_w + t * v_w`. -/
lemma summable_linear_mul_gaussian (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {δ : InfinitePlace F → ℝ} (hδ : ∀ w, 0 < δ w) (C : InfinitePlace F → ℝ)
    {K : ℝ} (hK : 0 ≤ K) :
    Summable (fun z : (J : Submodule (𝓞 F) F) ↦
      (K + ∑ w : InfinitePlace F, |realEmb w (z : F)|) *
        Real.exp (∑ w : InfinitePlace F,
          (-δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)|))) := by
  have hprod_le (z : (J : Submodule (𝓞 F) F)) :
      (K + ∑ w : InfinitePlace F, |realEmb w (z : F)|) ≤
        max K 1 * ∏ w : InfinitePlace F, (1 + |realEmb w (z : F)|) := by
    have h1 : ∀ s : Finset (InfinitePlace F),
        1 + ∑ w ∈ s, |realEmb w (z : F)| ≤ ∏ w ∈ s, (1 + |realEmb w (z : F)|) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hs0 : 0 ≤ ∑ w ∈ s, |realEmb w (z : F)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [abs_nonneg (realEmb a (z : F))]
    have hM1 : 1 ≤ max K 1 := le_max_right K 1
    have hKM : K ≤ max K 1 := le_max_left K 1
    have hsum_nn : 0 ≤ ∑ w : InfinitePlace F, |realEmb w (z : F)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc K + ∑ w, |realEmb w (z : F)|
        ≤ max K 1 + max K 1 * ∑ w, |realEmb w (z : F)| := by nlinarith
      _ = max K 1 * (1 + ∑ w, |realEmb w (z : F)|) := by ring
      _ ≤ max K 1 * ∏ w, (1 + |realEmb w (z : F)|) :=
          mul_le_mul_of_nonneg_left (h1 Finset.univ) (by linarith)
  let M_const : ℝ := max K 1 * ∏ w : InfinitePlace F, Real.exp ((C w + 1) ^ 2 / (2 * δ w))
  have hbase := (summable_real_gaussian_lattice J (fun w ↦ half_pos (hδ w))).mul_left M_const
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_) hbase
  · exact mul_nonneg (add_nonneg hK (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Real.exp_pos _).le
  · calc _ ≤ (max K 1 * ∏ w, (1 + |realEmb w (z : F)|)) *
          ∏ w, Real.exp (-δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)|) := by
          rw [← Real.exp_sum]
          exact mul_le_mul_of_nonneg_right (hprod_le z) (Real.exp_pos _).le
      _ = max K 1 * ∏ w, ((1 + |realEmb w (z : F)|) *
            Real.exp (-δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)|)) := by
          rw [mul_assoc, Finset.prod_mul_distrib]
      _ ≤ max K 1 * ∏ w, (Real.exp ((C w + 1) ^ 2 / (2 * δ w)) *
            Real.exp (-(δ w / 2) * (realEmb w (z : F)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [le_max_right K 1])
          have hpi (s : Finset (InfinitePlace F)) :
              ∏ w ∈ s, ((1 + |realEmb w (z : F)|) *
                Real.exp (-δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)|)) ≤
              ∏ w ∈ s, (Real.exp ((C w + 1) ^ 2 / (2 * δ w)) *
                Real.exp (-(δ w / 2) * (realEmb w (z : F)) ^ 2)) := by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert w s hw ih =>
              rw [Finset.prod_insert hw, Finset.prod_insert hw]
              exact mul_le_mul (one_add_abs_mul_exp_quad_le (hδ w) _) ih
                (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
          exact hpi Finset.univ
      _ = M_const * Real.exp (-∑ w, (δ w / 2) * (realEmb w (z : F)) ^ 2) := by
          dsimp only [M_const]
          rw [Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_neg_distrib, Real.exp_sum]
          simp only [neg_mul]

/-- Differentiates a lattice Gaussian series `∑' z : J, exp(π i ∑ (α_w (z_w + a_w + t v_w)^2 + 2 β_w (z_w + a_w + t v_w)))`
with respect to `t : ℝ` on `(-1, 1)`. -/
lemma hasDerivAt_tsum_gaussian_shift (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {α β : InfinitePlace F → ℂ} (hα : ∀ w, 0 < (α w).im)
    (a v : InfinitePlace F → ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    let term (z : (J : Submodule (𝓞 F) F)) (t : ℝ) : ℂ :=
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) ^ 2 +
          2 * β w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ)))
    let dterm (z : (J : Submodule (𝓞 F) F)) (t : ℝ) : ℂ :=
      (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) + β w) * (v w : ℂ)) * term z t
    HasDerivAt (fun t ↦ ∑' z, term z t) (∑' z, dterm z t₀) t₀ := by
  intro term dterm
  let δ (w : InfinitePlace F) : ℝ := Real.pi * (α w).im
  have hδ (w : InfinitePlace F) : 0 < δ w := mul_pos Real.pi_pos (hα w)
  let M_av (w : InfinitePlace F) : ℝ := |a w| + |v w|
  let C_w (w : InfinitePlace F) : ℝ := 2 * δ w * M_av w + 2 * Real.pi * ‖β w‖
  let D_w (w : InfinitePlace F) : ℝ := 2 * Real.pi * ‖β w‖ * M_av w
  let S_v : ℝ := 2 * Real.pi * (1 + ∑ w : InfinitePlace F, (‖α w‖ + ‖β w‖) * (1 + M_av w) * |v w|)
  have hSv_nn : 0 ≤ S_v := by positivity
  let bound (z : (J : Submodule (𝓞 F) F)) : ℝ :=
    (S_v * Real.exp (∑ w, D_w w)) * ((1 + ∑ w : InfinitePlace F, |realEmb w (z : F)|) *
      Real.exp (∑ w : InfinitePlace F, (-δ w * (realEmb w (z : F)) ^ 2 + C_w w * |realEmb w (z : F)|)))
  have hbound_summ : Summable bound :=
    (summable_linear_mul_gaussian J hδ C_w (K := 1) zero_le_one).mul_left _
  have hterm_norm (z : (J : Submodule (𝓞 F) F)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖term z t‖ ≤ Real.exp (∑ w, D_w w) *
        Real.exp (∑ w, (-δ w * (realEmb w (z : F)) ^ 2 + C_w w * |realEmb w (z : F)|)) := by
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    rw [Complex.norm_exp, ← Real.exp_add, ← Finset.sum_add_distrib]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) ^ 2 +
          2 * β w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ))).re =
        ∑ w : InfinitePlace F,
          (-δ w * (realEmb w (z : F) + a w + t * v w) ^ 2 -
            2 * Real.pi * (β w).im * (realEmb w (z : F) + a w + t * v w)) := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      set r := realEmb w (z : F) + a w + t * v w
      simp [δ, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]; ring
    rw [hre]; refine Finset.sum_le_sum fun w _ ↦ ?_
    set x := realEmb w (z : F); set s := a w + t * v w
    have hs : |s| ≤ M_av w := calc |a w + t * v w| ≤ |a w| + |t * v w| := abs_add_le _ _
      _ = |a w| + |t| * |v w| := by rw [abs_mul]
      _ ≤ |a w| + 1 * |v w| := by nlinarith [abs_nonneg (v w)]
      _ = M_av w := by ring
    have h1 : -δ w * (x + s) ^ 2 ≤ -δ w * x ^ 2 + 2 * δ w * M_av w * |x| := by
      have : -2 * x * s ≤ 2 * |x| * |s| := by
        have := neg_abs_le (x * s); rw [abs_mul] at this; linarith
      have : 2 * |x| * |s| ≤ 2 * |x| * M_av w := by nlinarith [abs_nonneg x]
      nlinarith [hδ w, sq_nonneg s]
    have h2 : -2 * Real.pi * (β w).im * (x + s) ≤ 2 * Real.pi * ‖β w‖ * (|x| + M_av w) := by
      have him : |(β w).im| ≤ ‖β w‖ := Complex.abs_im_le_norm (β w)
      have hxs : |x + s| ≤ |x| + M_av w := (abs_add_le x s).trans (by linarith)
      have := le_abs_self (-(β w).im * (x + s))
      rw [abs_mul, abs_neg] at this
      have : |(β w).im| * |x + s| ≤ ‖β w‖ * (|x| + M_av w) :=
        mul_le_mul him hxs (abs_nonneg _) (norm_nonneg _)
      nlinarith [Real.pi_pos]
    dsimp only [D_w, C_w]; linarith
  have hhd (z : (J : Submodule (𝓞 F) F)) (t : ℝ) (_ : t ∈ Set.Ioo (-1 : ℝ) 1) :
      HasDerivAt (term z) (dterm z t) t := by
    have hlin (w : InfinitePlace F) :
        HasDerivAt (fun s : ℝ ↦ ((realEmb w (z : F) + a w + s * v w : ℝ) : ℂ)) (v w : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ realEmb w (z : F) + a w + s * v w) (v w) t := by
        simpa using ((hasDerivAt_id t).mul_const (v w)).const_add (realEmb w (z : F) + a w)
      exact hr.ofReal_comp
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ w : InfinitePlace F,
          (α w * ((realEmb w (z : F) + a w + s * v w : ℝ) : ℂ) ^ 2 +
            2 * β w * ((realEmb w (z : F) + a w + s * v w : ℝ) : ℂ)))
        (∑ w : InfinitePlace F,
          (2 * (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) + β w) * (v w : ℂ))) t := by
      refine HasDerivAt.fun_sum fun w _ ↦ ?_
      have h1 := ((hlin w).pow 2).const_mul (α w)
      have h2 := (hlin w).const_mul (2 * β w)
      exact (h1.add h2).congr_deriv (by simp; ring)
    have hmul := hsum.const_mul (Real.pi * Complex.I)
    exact hmul.cexp.congr_deriv (by
      dsimp only [dterm, term]; rw [mul_comm (Complex.exp _)]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hbound (z : (J : Submodule (𝓞 F) F)) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖dterm z t‖ ≤ bound z := by
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    dsimp only [dterm]; rw [norm_mul]
    have hfac : ‖2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) + β w) * (v w : ℂ)‖ ≤
        S_v * (1 + ∑ w : InfinitePlace F, |realEmb w (z : F)|) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hsum_le : ‖∑ w : InfinitePlace F,
          (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) + β w) * (v w : ℂ)‖ ≤
          ∑ w : InfinitePlace F, ((‖α w‖ + ‖β w‖) * (1 + M_av w) * |v w|) *
            (1 + ∑ u : InfinitePlace F, |realEmb u (z : F)|) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hxs : |realEmb w (z : F) + a w + t * v w| ≤ |realEmb w (z : F)| + M_av w := by
          calc _ ≤ |realEmb w (z : F)| + |a w + t * v w| := by rw [add_assoc]; exact abs_add_le _ _
            _ ≤ |realEmb w (z : F)| + (|a w| + |t| * |v w|) := by
                gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
            _ ≤ |realEmb w (z : F)| + M_av w := by dsimp [M_av]; nlinarith [abs_nonneg (v w)]
        have hxw : |realEmb w (z : F)| ≤ ∑ u : InfinitePlace F, |realEmb u (z : F)| :=
          Finset.single_le_sum (f := fun u : InfinitePlace F ↦ |realEmb u (z : F)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
        have h1 : ‖α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ) + β w‖ ≤
            (‖α w‖ + ‖β w‖) * (1 + M_av w) * (1 + ∑ u, |realEmb u (z : F)|) := by
          have htri := norm_add_le (α w * ((realEmb w (z : F) + a w + t * v w : ℝ) : ℂ)) (β w)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
          have hM_nn : 0 ≤ M_av w := by positivity
          have hS_nn : 0 ≤ ∑ u : InfinitePlace F, |realEmb u (z : F)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hle1 : |realEmb w (z : F) + a w + t * v w| ≤
              (1 + M_av w) * (1 + ∑ u, |realEmb u (z : F)|) := by nlinarith
          have hle2 : (1 : ℝ) ≤ (1 + M_av w) * (1 + ∑ u, |realEmb u (z : F)|) := by nlinarith
          nlinarith [norm_nonneg (α w), norm_nonneg (β w)]
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (v w))
        linarith
      rw [← Finset.sum_mul] at hsum_le
      have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
      have hS_nn : 0 ≤ 1 + ∑ u : InfinitePlace F, |realEmb u (z : F)| := by positivity
      dsimp only [S_v]
      calc 2 * Real.pi * _ ≤ 2 * Real.pi * ((∑ w, (‖α w‖ + ‖β w‖) * (1 + M_av w) * |v w|) *
              (1 + ∑ u, |realEmb u (z : F)|)) := mul_le_mul_of_nonneg_left hsum_le hpi_nn
        _ ≤ 2 * Real.pi * ((1 + ∑ w, (‖α w‖ + ‖β w‖) * (1 + M_av w) * |v w|) *
              (1 + ∑ u, |realEmb u (z : F)|)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hS_nn) hpi_nn
        _ = _ := by ring
    calc _ ≤ (S_v * (1 + ∑ w, |realEmb w (z : F)|)) * (Real.exp (∑ w, D_w w) *
            Real.exp (∑ w, (-δ w * (realEmb w (z : F)) ^ 2 + C_w w * |realEmb w (z : F)|))) :=
          mul_le_mul hfac (hterm_norm z ht) (norm_nonneg _) (by positivity)
      _ = bound z := by dsimp only [bound]; ring
  have hsum0 : Summable (fun z ↦ term z t₀) :=
    Summable.of_norm_bounded ((summable_linear_mul_gaussian J hδ C_w (K := 1) zero_le_one).mul_left (Real.exp (∑ w, D_w w)))
      fun z ↦ (hterm_norm z ht₀).trans <| by
        have h1 : (1 : ℝ) ≤ 1 + ∑ w : InfinitePlace F, |realEmb w (z : F)| :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h1) (Real.exp_pos _).le
  exact hasDerivAt_tsum_of_isPreconnected hbound_summ isOpen_Ioo isPreconnected_Ioo hhd hbound ht₀ hsum0 ht₀

end HermitePoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
