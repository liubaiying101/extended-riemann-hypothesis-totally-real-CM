module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Analytic.FourierTorus
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Analytical Cusp-Bound Helpers for Hilbert Theta Series

Provides the summability estimates for Gaussian and dual-lattice sums, the `ℤ`-modulo-`m`
coset decomposition of `𝓞 F`, and the Poisson-ready coset norm bound for
`rmThetaAb e n a b (γ • τ)` when `γ 1 0 ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section CuspBoundsBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
lemma realEmb_pos_of_totallyPositive {e : F} (he : NumberField.IsTotallyPositive e)
    (w : InfinitePlace F) : 0 < realEmb w e :=
  NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)

lemma summable_exp_neg_weighted_sq {e : F} (he : NumberField.IsTotallyPositive e)
    {c : ℝ} (hc : 0 < c) (a : F) :
    Summable fun x : 𝓞 F ↦
      Real.exp (-c * ∑ w : InfinitePlace F, realEmb w e * (realEmb w ((x : F) + a)) ^ 2) := by
  let τ₀ : HilbertHalfSpace F := fun _ ↦
    ⟨c / Real.pi * Complex.I, by simpa using div_pos hc Real.pi_pos⟩
  have hsum := (summable_rmThetaTerm he Nat.one_ne_zero τ₀ a (0 : InfinitePlace F → ℂ)).norm
  refine hsum.congr fun x ↦ ?_
  rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
    Complex.im_sum, mul_neg]
  congr 1
  rw [neg_mul, neg_inj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have him : (τ₀ w : ℂ).im = c / Real.pi := by simp [τ₀]
  have hre : ((realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ₀ w : ℂ)).im =
      (realEmb w ((x : F) + a)) ^ 2 * (c / Real.pi) := by
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, him]
  simp only [Nat.cast_one, Pi.zero_apply, mul_zero, add_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hre]
  push_cast
  simp only [one_mul, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero]

lemma summable_exp_neg_dual_sq {e : F} (he : NumberField.IsTotallyPositive e)
    {c : ℝ} (hc : 0 < c) :
    Summable fun ξ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F) ↦
      Real.exp (-c * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 / realEmb w e) := by
  let D := differentIdeal ℤ (𝓞 F)
  let N : ℕ := D.absNorm
  have hD_ne : D ≠ ⊥ := differentIdeal_ne_bot
  have hD_nzd : D ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨fun _ h ↦ (Ideal.mul_eq_bot.mp (by simpa [Ideal.zero_eq_bot] using h)).resolve_left hD_ne,
     fun _ h ↦ (Ideal.mul_eq_bot.mp (by simpa [Ideal.zero_eq_bot] using h)).resolve_right hD_ne⟩
  have hN_pos : 0 < N := Ideal.absNorm_pos_of_nonZeroDivisors ⟨D, hD_nzd⟩
  have hN_mem : (N : 𝓞 F) ∈ D := Ideal.absNorm_mem D
  have hdual : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (D : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
  have hD0 : (D : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hD_ne
  have hmem_mul (ξ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F)) : (N : F) * (ξ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (N : F) ∈ (D : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨(N : 𝓞 F), hN_mem, by simp⟩
    have hmul : (N : F) * (ξ : F) ∈
        (D : FractionalIdeal (𝓞 F)⁰ F) * (D : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
      FractionalIdeal.mul_mem_mul h1 (hdual ▸ ξ.2)
    rwa [mul_inv_cancel₀ hD0] at hmul
  let φ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F) → 𝓞 F := fun ξ ↦
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hmem_mul ξ)).choose
  have hφ_eq (ξ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F)) : ((φ ξ : 𝓞 F) : F) = (N : F) * (ξ : F) :=
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hmem_mul ξ)).choose_spec
  have hφ_inj : Function.Injective φ := fun ξ₁ ξ₂ h ↦ Subtype.ext <| by
    have heq : (N : F) * (ξ₁ : F) = (N : F) * (ξ₂ : F) := by
      rw [← hφ_eq ξ₁, ← hφ_eq ξ₂, h]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne') heq
  let emax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ realEmb w e
  have hemax : 0 < emax := (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
    ⟨Classical.arbitrary _, Finset.mem_univ _, realEmb_pos_of_totallyPositive he _⟩
  let c' : ℝ := c / ((N : ℝ) ^ 2 * emax ^ 2)
  have hc' : 0 < c' := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun ξ ↦ Real.exp_le_exp.mpr ?_)
    ((summable_exp_neg_weighted_sq he hc' 0).comp_injective hφ_inj)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  calc c' * ∑ w, realEmb w e * (realEmb w (((φ ξ : 𝓞 F) : F) + 0)) ^ 2
      = ∑ w, c' * realEmb w e * ((N : ℝ) * realEmb w (ξ : F)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by
          rw [add_zero, hφ_eq ξ, map_mul, map_natCast, mul_assoc]
    _ = ∑ w, (c * (realEmb w e / emax) ^ 2) * ((realEmb w (ξ : F)) ^ 2 / realEmb w e) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hew : realEmb w e ≠ 0 := (realEmb_pos_of_totallyPositive he w).ne'
        simp only [c']; field_simp [hew, hemax.ne', hN_pos.ne']
    _ ≤ ∑ w, c * ((realEmb w (ξ : F)) ^ 2 / realEmb w e) := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ?_
          (div_nonneg (sq_nonneg _) (realEmb_pos_of_totallyPositive he w).le)
        have h1 : realEmb w e / emax ≤ 1 := (div_le_one hemax).mpr
          (Finset.le_sup' (fun v : InfinitePlace F ↦ realEmb v e) (Finset.mem_univ w))
        have h2 : 0 ≤ realEmb w e / emax :=
          div_nonneg (realEmb_pos_of_totallyPositive he w).le hemax.le
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ h2 h1 (n := 2)) hc.le
    _ = c * ∑ w, (realEmb w (ξ : F)) ^ 2 / realEmb w e := (Finset.mul_sum _ _ _).symm

omit [IsTotallyReal F] in
lemma exists_nat_mul_mem_one (t : F) :
    ∃ m : ℕ, 0 < m ∧ (m : F) * t ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨num, den, hden, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  let I : Ideal (𝓞 F) := Ideal.span {den}
  have hI0 : I ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero hden
  let I_nzd : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_iff.mpr
    ⟨fun _ h ↦ (Ideal.mul_eq_bot.mp (by simpa [Ideal.zero_eq_bot] using h)).resolve_left hI0,
     fun _ h ↦ (Ideal.mul_eq_bot.mp (by simpa [Ideal.zero_eq_bot] using h)).resolve_right hI0⟩⟩
  let m : ℕ := I.absNorm
  have hm_pos : 0 < m := Ideal.absNorm_pos_of_nonZeroDivisors I_nzd
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  refine ⟨m, hm_pos, (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k * num, ?_⟩⟩
  have hden0 : (den : F) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr (nonZeroDivisors.ne_zero hden)
  have hm_eq : (m : F) = (den : F) * (k : F) := by exact_mod_cast hk
  rw [← hnd, hm_eq]; push_cast; field_simp [hden0]

omit [IsTotallyReal F] in
lemma one_le_dual_one :
    (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.dual ℤ ℚ 1 := by
  intro x hx
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
  refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun y hy ↦ ?_
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
  refine ⟨Algebra.trace ℤ (𝓞 F) (a * b), ?_⟩
  simp only [Algebra.traceForm_apply, ← map_mul]
  simpa only [eq_intCast] using Algebra.coe_trace_int (a * b)

def quotProdEquiv (m : ℕ) (hm : m ≠ 0) :
    (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) × 𝓞 F ≃ 𝓞 F := by
  let I := Ideal.span {(m : 𝓞 F)}
  have hm0 : (m : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let toFun : (𝓞 F ⧸ I) × 𝓞 F → 𝓞 F := fun p ↦ Quotient.out p.1 + (m : 𝓞 F) * p.2
  have hex (x : 𝓞 F) : ∃ z : 𝓞 F, Quotient.out (Ideal.Quotient.mk I x) + (m : 𝓞 F) * z = x := by
    have hmem : x - Quotient.out (Ideal.Quotient.mk I x) ∈ I :=
      Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk I x)).symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨z, by linear_combination -hz⟩
  refine ⟨toFun, fun x ↦ (Ideal.Quotient.mk I x, (hex x).choose), fun ⟨r, z⟩ ↦ ?_,
    fun x ↦ (hex x).choose_spec⟩
  have hmk : Ideal.Quotient.mk I (toFun (r, z)) = r := by
    change Ideal.Quotient.mk I (Quotient.out r + (m : 𝓞 F) * z) = r
    have hzI : (m : 𝓞 F) * z ∈ I := Ideal.mul_mem_right z I (Ideal.subset_span rfl)
    rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hzI, add_zero]
    exact Quotient.out_eq r
  ext1
  · exact hmk
  · have hmk' : Quotient.out (Ideal.Quotient.mk I (Quotient.out r + (m : 𝓞 F) * z)) =
        Quotient.out r := congrArg Quotient.out hmk
    have hq := (hex (Quotient.out r + (m : 𝓞 F) * z)).choose_spec
    have hq' : Quotient.out r + (m : 𝓞 F) * (hex (Quotient.out r + (m : 𝓞 F) * z)).choose =
        Quotient.out r + (m : 𝓞 F) * z := by
      conv_lhs => arg 1; rw [← hmk']
      exact hq
    exact mul_left_cancel₀ hm0 (by linear_combination hq')

/-- Rescaled upper-half-plane coordinate `ζ(τ) = c(cτ + d)/Δ` for `γ 1 0 ≠ 0`. -/
def cNeZeroZeta (γ : GL (Fin 2) F) (hγ : γ ∈ GL2Plus F) (hc : γ 1 0 ≠ 0)
    (τ : HilbertHalfSpace F) : HilbertHalfSpace F := fun w ↦
  ⟨(realEmb w (γ 1 0) * (realEmb w (γ 1 0) * (τ w : ℂ) + realEmb w (γ 1 1))) /
      realEmb w (γ.det : F), by
    have hdet_pos : NumberField.IsTotallyPositive (γ.det : F) := mem_GL2Plus_iff.mp hγ
    have him : ((realEmb w (γ 1 0) * (realEmb w (γ 1 0) * (τ w : ℂ) + realEmb w (γ 1 1))) /
        (realEmb w (γ.det : F) : ℂ)).im =
        (realEmb w (γ 1 0)) ^ 2 / realEmb w (γ.det : F) * (τ w).im := by
      rw [show (realEmb w (γ 1 0) : ℂ) *
            ((realEmb w (γ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ 1 1) : ℂ)) /
            (realEmb w (γ.det : F) : ℂ) =
          ((realEmb w (γ 1 0) ^ 2 / realEmb w (γ.det : F) : ℝ) : ℂ) * (τ w : ℂ) +
            ((realEmb w (γ 1 0) * realEmb w (γ 1 1) / realEmb w (γ.det : F) : ℝ) : ℂ) by
          push_cast; ring]
      rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; rfl
    rw [him]
    exact mul_pos (div_pos (sq_pos_of_ne_zero (mt (map_eq_zero (realEmb w)).mp hc))
      (realEmb_pos_of_totallyPositive hdet_pos w)) (τ w).im_pos⟩

lemma cNeZeroZeta_im (γ : GL (Fin 2) F) (hγ : γ ∈ GL2Plus F) (hc : γ 1 0 ≠ 0)
    (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (cNeZeroZeta γ hγ hc τ w).im =
      (realEmb w (γ 1 0)) ^ 2 / realEmb w (γ.det : F) * (τ w).im := by
  change (cNeZeroZeta γ hγ hc τ w : ℂ).im = _
  dsimp only [cNeZeroZeta, UpperHalfPlane.coe_mk]
  rw [show ((realEmb w (γ 1 0) : ℂ) *
        ((realEmb w (γ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ 1 1) : ℂ)) /
        (realEmb w (γ.det : F) : ℂ)) =
      ((realEmb w (γ 1 0) ^ 2 / realEmb w (γ.det : F) : ℝ) : ℂ) * (τ w : ℂ) +
        ((realEmb w (γ 1 0) * realEmb w (γ 1 1) / realEmb w (γ.det : F) : ℝ) : ℂ) by
      push_cast; ring]
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]; rfl

/-- Inverted variable `-1 / cNeZeroZeta γ hγ hc τ` for Poisson summation. -/
def cNeZeroZetaInv (γ : GL (Fin 2) F) (hγ : γ ∈ GL2Plus F) (hc : γ 1 0 ≠ 0)
    (τ : HilbertHalfSpace F) : HilbertHalfSpace F := fun w ↦
  ⟨-1 / (cNeZeroZeta γ hγ hc τ w : ℂ), by
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (cNeZeroZeta γ hγ hc τ w).im_pos
      (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (cNeZeroZeta γ hγ hc τ w)))⟩

lemma rmThetaAb_coset_norm_le {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a b : F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hc : γ 1 0 ≠ 0)
    {m₁ m₂ m₃ : ℕ}
    (h1 : (m₁ : F) * ((n : F) * e * (γ 0 0 / γ 1 0)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (h2 : (m₂ : F) * (2 * (n : F) * e * a * (γ 0 0 / γ 1 0)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (h3 : (m₃ : F) * ((n : F) * e * b) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hm_pos : 0 < 2 * m₁ * m₂ * m₃)
    [Fintype (𝓞 F ⧸ Ideal.span {((2 * m₁ * m₂ * m₃ : ℕ) : 𝓞 F)})]
    (τ : HilbertHalfSpace F) :
    let m : ℕ := 2 * m₁ * m₂ * m₃
    ‖rmThetaAb e n a b (γ • τ)‖ ≤ ∑ r : 𝓞 F ⧸ Ideal.span {(m : 𝓞 F)},
      ‖rmClassicalThetaNull e (n * m ^ 2) ((((Quotient.out r : 𝓞 F) : F) + a) / (m : F))
        (cNeZeroZetaInv γ hγ hc τ)‖ := by
  let c := γ 1 0; let a₀ := γ 0 0; let d₀ := γ 1 1; let Δ : F := γ.det
  let m : ℕ := 2 * m₁ * m₂ * m₃
  let I := Ideal.span {(m : 𝓞 F)}
  have hdet_pos : NumberField.IsTotallyPositive Δ := mem_GL2Plus_iff.mp hγ
  have he_gtau (w : InfinitePlace F) :
      ((γ • τ) w : ℂ) = (realEmb w (a₀ / c) : ℂ) + (-1 / (cNeZeroZeta γ hγ hc τ w : ℂ)) := by
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ w)]
    have hcw : (realEmb w c : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
    have hΔw : (realEmb w Δ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (realEmb_pos_of_totallyPositive hdet_pos w).ne'
    have hden : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    have hdetw : realEmb w a₀ * realEmb w d₀ - realEmb w (γ 0 1) * realEmb w c = realEmb w Δ := by
      have h := congrArg (realEmb w) (show γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = Δ from by
        rw [← Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) F)]; rfl)
      simpa [map_sub, map_mul] using h
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.map_apply, cNeZeroZeta, UpperHalfPlane.coe_mk, map_div₀]
    dsimp only [a₀, c, d₀, Δ]
    rw [Complex.ofReal_div]
    have hdetC : (realEmb w (γ 0 0) : ℂ) * (realEmb w (γ 1 1) : ℂ) -
        (realEmb w (γ 0 1) : ℂ) * (realEmb w (γ 1 0) : ℂ) = (realEmb w (γ.det : F) : ℂ) := by
      exact_mod_cast hdetw
    have hcw' : (realEmb w (γ 1 0) : ℂ) ≠ 0 := hcw
    have hΔw' : (realEmb w (γ.det : F) : ℂ) ≠ 0 := hΔw
    have hden' : (realEmb w (γ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ 1 1) : ℂ) ≠ 0 := by
      simpa [toGLReal, UpperHalfPlane.denom] using hden
    have hden₂ : (τ w : ℂ) * (realEmb w (γ 1 0) : ℂ) + (realEmb w (γ 1 1) : ℂ) ≠ 0 := by
      rw [mul_comm]; exact hden'
    have hden₃ : (realEmb w (γ 1 0) : ℂ) * ((realEmb w (γ 1 0) : ℂ) * (τ w : ℂ) +
        (realEmb w (γ 1 1) : ℂ)) ≠ 0 := mul_ne_zero hcw' hden'
    field_simp [hcw', hΔw', hden', hden₂, hden₃]; linear_combination -hdetC
  have hsum := summable_rmThetaTerm he hn (γ • τ) a (fun w ↦ (realEmb w b : ℂ))
  let eqv := quotProdEquiv (F := F) m hm_pos.ne'
  have hsum_prod : Summable fun p : (𝓞 F ⧸ I) × 𝓞 F ↦
      rmThetaTerm e n (γ • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv p) :=
    (eqv.summable_iff).mpr hsum
  rw [rmThetaAb, rmClassicalTheta, ← eqv.tsum_eq,
    hsum_prod.tsum_prod' (fun r ↦ hsum_prod.comp_injective fun z₁ z₂ h ↦ by simpa using h),
    tsum_fintype]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hcos_eq : ∃ C : ℂ, ‖C‖ = 1 ∧
      (∑' z : 𝓞 F, rmThetaTerm e n (γ • τ) a (fun w ↦ (realEmb w b : ℂ)) (eqv (r, z))) =
      C * rmClassicalThetaNull e (n * m ^ 2) ((((Quotient.out r : 𝓞 F) : F) + a) / (m : F))
        (cNeZeroZetaInv γ hγ hc τ) := by
    let rF : F := (Quotient.out r : 𝓞 F)
    let φR : ℝ := Real.pi * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e * ((realEmb w (rF + a)) ^ 2 * realEmb w (a₀ / c) +
        2 * realEmb w (rF + a) * realEmb w b))
    let φ : ℂ := (φR : ℂ) * Complex.I
    have hC_norm : ‖Complex.exp φ‖ = 1 := by
      rw [Complex.norm_exp]; simp [φ]
    refine ⟨Complex.exp φ, hC_norm, ?_⟩
    have hnm : n * m ^ 2 ≠ 0 := mul_ne_zero hn (pow_ne_zero 2 hm_pos.ne')
    rw [rmClassicalThetaNull, rmClassicalTheta,
      ← (summable_rmThetaTerm he hnm (cNeZeroZetaInv γ hγ hc τ) _
        (0 : InfinitePlace F → ℂ)).tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    have hmod_int : ∃ u : (1 : FractionalIdeal (𝓞 F)⁰ F),
        (n : F) * e * ((((eqv (r, z) : 𝓞 F) : F) + a) ^ 2 - (rF + a) ^ 2) * (a₀ / c) +
        2 * ((n : F) * e * (((eqv (r, z) : 𝓞 F) : F) - rF) * b) = 2 * (u : F) := by
      have heqv_val : ((eqv (r, z) : 𝓞 F) : F) = rF + (m : F) * (z : F) := by
        change (((Quotient.out r + (m : 𝓞 F) * z : 𝓞 F) : F)) = rF + (m : F) * (z : F)
        simp [rF, map_add, map_mul, map_natCast]
      rw [heqv_val]
      have hid : (n : F) * e * (((rF + (m : F) * (z : F)) + a) ^ 2 - (rF + a) ^ 2) * (a₀ / c) +
          2 * ((n : F) * e * ((rF + (m : F) * (z : F)) - rF) * b) =
          2 * ((2 * (m₁ : F) * (m₂ : F) ^ 2 * (m₃ : F) ^ 2 * (z : F) ^ 2) *
              ((m₁ : F) * ((n : F) * e * (a₀ / c))) +
            (2 * (m₂ : F) * (m₃ : F) * rF * (z : F)) *
              ((m₁ : F) * ((n : F) * e * (a₀ / c))) +
            ((m₁ : F) * (m₃ : F) * (z : F)) *
              ((m₂ : F) * (2 * (n : F) * e * a * (a₀ / c))) +
            (2 * (m₁ : F) * (m₂ : F) * (z : F)) *
              ((m₃ : F) * ((n : F) * e * b))) := by
        simp only [m]; push_cast; ring
      have hsmul (u : 𝓞 F) {x y : F} (hxy : ((u : 𝓞 F) : F) * x = y)
          (hx : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
        exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨u * w, by rw [← hxy, ← hw]; simp⟩
      have hadd {x y : F} (hx : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
          (hy : y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
          x + y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        obtain ⟨a', ha'⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
        obtain ⟨b', hb'⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
        exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨a' + b', by simp [ha', hb']⟩
      exact ⟨⟨_, hadd (hadd (hadd
          (hsmul (2 * (m₁ : 𝓞 F) * (m₂ : 𝓞 F) ^ 2 * (m₃ : 𝓞 F) ^ 2 * z ^ 2)
            (by simp only [map_mul, map_pow, map_natCast, map_ofNat, a₀, c]) h1)
          (hsmul (2 * (m₂ : 𝓞 F) * (m₃ : 𝓞 F) * Quotient.out r * z)
            (by simp only [map_mul, map_natCast, map_ofNat, rF, a₀, c]) h1))
          (hsmul ((m₁ : 𝓞 F) * (m₃ : 𝓞 F) * z)
            (by simp only [map_mul, map_natCast, a₀, c]) h2))
          (hsmul (2 * (m₁ : 𝓞 F) * (m₂ : 𝓞 F) * z)
            (by simp only [map_mul, map_natCast, map_ofNat]) h3)⟩, hid⟩
    obtain ⟨u, hu⟩ := hmod_int
    have hexp1 : Complex.exp (Real.pi * Complex.I *
        ∑ w : InfinitePlace F, 2 * (realEmb w (u : F) : ℂ)) = 1 := by
      have hdu : (u : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        one_le_dual_one u.2
      obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hdu 1
        (FractionalIdeal.one_mem_one _)
      have htr : ∑ w : InfinitePlace F, (realEmb w (u : F) : ℂ) = (k : ℂ) := by
        rw [← trace_eq_sum_realEmb (u : F),
          show (u : F) = (u : F) * 1 from (mul_one _).symm,
          ← Algebra.traceForm_apply, ← hk]; simp
      rw [show Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w (u : F) : ℂ) =
          k * (2 * Real.pi * Complex.I) by rw [← Finset.mul_sum, htr]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [rmThetaTerm, rmThetaTerm, ← Complex.exp_add]
    conv_rhs => rw [← mul_one (Complex.exp _), ← hexp1, ← Complex.exp_add]
    congr 1
    have hφ_sum : φ = Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) * ((realEmb w (rF + a) : ℂ) ^ 2 * (realEmb w (a₀ / c) : ℂ) +
          2 * (realEmb w (rF + a) : ℂ) * (realEmb w b : ℂ))) := by
      simp only [φ, φR, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [hφ_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have he_gt := he_gtau w
    have huw := congrArg (realEmb w) hu
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_natCast, map_ofNat] at huw
    have huwC : (((n : ℂ) * (realEmb w e : ℂ) * (((realEmb w ((eqv (r, z) : 𝓞 F) : F) : ℂ) +
          (realEmb w a : ℂ)) ^ 2 - ((realEmb w rF : ℂ) + (realEmb w a : ℂ)) ^ 2) *
        ((realEmb w a₀ : ℂ) / (realEmb w c : ℂ)) +
        2 * ((n : ℂ) * (realEmb w e : ℂ) * ((realEmb w ((eqv (r, z) : 𝓞 F) : F) : ℂ) -
          (realEmb w rF : ℂ)) * (realEmb w b : ℂ)))) =
        2 * (realEmb w (u : F) : ℂ) := by
      exact_mod_cast huw
    have hm0F : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have heqv_w : (realEmb w ((eqv (r, z) : 𝓞 F) : F) : ℂ) =
        (realEmb w rF : ℂ) + (m : ℂ) * (realEmb w (z : F) : ℂ) := by
      change (realEmb w (((Quotient.out r + (m : 𝓞 F) * z : 𝓞 F) : F)) : ℂ) = _
      simp [rF, map_add, map_mul, map_natCast]
    rw [he_gt]
    simp only [Pi.zero_apply, mul_zero, add_zero, map_add, map_div₀, map_natCast,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, cNeZeroZetaInv,
      UpperHalfPlane.coe_mk]
    rw [heqv_w] at huwC ⊢
    have halg : (((realEmb w (z : F) : ℂ) + ((realEmb w rF : ℂ) + (realEmb w a : ℂ)) /
          (m : ℂ)) ^ 2 * ((n * m ^ 2 : ℕ) : ℂ)) =
        ((n : ℂ) * ((realEmb w rF : ℂ) + (m : ℂ) * (realEmb w (z : F) : ℂ) +
          (realEmb w a : ℂ)) ^ 2) := by
      push_cast; field_simp [hm0F]; ring
    dsimp only [rF] at huwC halg ⊢
    linear_combination Real.pi * Complex.I * huwC -
      Real.pi * Complex.I * ((realEmb w e : ℂ) * (-1 / (cNeZeroZeta γ hγ hc τ w : ℂ))) * halg
  obtain ⟨C, hCn, hC⟩ := hcos_eq
  rw [hC, norm_mul, hCn, one_mul]

end CuspBoundsBase

end Lib.HilbertModularForms.Geometry.Engine
