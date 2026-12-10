module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetOrthog
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCuspBoundsBase
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Coset Poisson Summation: Summability and `I₀ / I` Character Collapse (`c ≠ 0`)

Proves `poisson_coset_u0_summable` (norm-summability of the Poisson-dual `u₀ : 𝓞_F` series) and
`poisson_coset_y_collapse` (interchange of the finite `I₀ / I` sum with `∑' u₀ : 𝓞_F`, character
orthogonality collapse, and re-indexing onto `x : 𝓞_F`).
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section PoissonCollapse

/-- Norm-summability of the Poisson-dual `u₀ : 𝓞_F` series on `cosetJ`. -/
theorem poisson_coset_u0_summable {e : F} (he : NumberField.IsTotallyPositive e)
    {n N : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F)
    (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1) (τ : HilbertHalfSpace F) (sh : F) :
    let ζ := cNeZeroZetaInv γ' hGL hc' τ
    let α_dual : F := (n : F) * e / ((N : F) * γ' 1 0)
    Summable (fun u₀ : 𝓞 F ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
        (-1 / (ζ w : ℂ)) +
      2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w sh : ℂ)))) := by
  intro ζ α_dual
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hτ' : ∀ w : InfinitePlace F, 0 < ((τ w : ℂ) / ((N : ℝ) ^ 2 : ℝ)).im := fun w ↦ by
    rw [Complex.div_ofReal_im]
    exact div_pos (τ w).im_pos (sq_pos_of_pos (Nat.cast_pos.mpr hNpos))
  let τ' : HilbertHalfSpace F := fun w ↦ ⟨(τ w : ℂ) / ((N : ℝ) ^ 2 : ℝ), hτ' w⟩
  refine Summable.of_norm_bounded (summable_rmThetaTerm he hn τ' 0 0).norm fun u₀ ↦ ?_
  rw [Complex.norm_exp, rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul,
    Complex.I_mul_re, Complex.im_sum, mul_neg, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
    Complex.im_sum, mul_neg]
  refine le_of_eq (congrArg Real.exp (congrArg Neg.neg (congrArg (Real.pi * ·)
    (Finset.sum_congr rfl fun w _ ↦ ?_))))
  have hzeta_w := (smul_eq_div_add_neg_inv_cNeZeroZetaInv hGL hc' hdet' τ w).2
  simp only [ζ] at hzeta_w ⊢
  rw [hzeta_w]
  have hew : ((n : ℝ) * realEmb w e : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (realEmb_pos_of_totallyPositive he w).ne')
  have hcw : (realEmb w (γ' 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
  have hNw : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hexp_eq : ((realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w (γ' 1 0) : ℂ) *
          ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ))) +
      2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w sh : ℂ)) =
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((u₀ : F) + 0) : ℂ) ^ 2 * (τ' w : ℂ) +
      ((realEmb w (n * e * (u₀ : F) ^ 2 * (γ' 1 1 / ((N : F) ^ 2 * γ' 1 0)) +
        2 * (α_dual * (u₀ : F)) * sh) : ℝ) : ℂ) := by
    simp only [α_dual, τ', map_add, map_mul, map_div₀, map_pow, map_natCast, map_ofNat,
      add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    field_simp [hew, hcw, hNw]; ring
  rw [hexp_eq, Complex.add_im, Complex.ofReal_im, add_zero]
  simp only [Pi.zero_apply, mul_zero, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
  ring

/-- Collapses the `y : I₀ ⧸ I.submoduleOf I₀` character sum after Poisson summation on `cosetJ`,
simplifying `N ^ [F : ℚ] * pre_J` to `pre` and re-indexing the surviving `u₀` onto `x : 𝓞_F`. -/
theorem poisson_coset_y_collapse {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F) (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1)
    {a₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
    {a : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F))
    (b : F) (τ : HilbertHalfSpace F) (r₁ : 𝓞 F) :
    let A := γ' 0 0
    let C := γ' 1 0
    let D := γ' 1 1
    let he0 := ne_zero_of_isTotallyPositive he.2.1
    let hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
    let N : ℕ := 2 * r * n * polDegree P e
    let J₀ := cosetJ0 e C n he0 hn hc'
    let J := cosetJ P e C n r he0 hn hr hd0 hc'
    let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
    let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)} * I₀
    let _ : Finite (I₀ ⧸ I.submoduleOf I₀) :=
      (card_subIdealQuot (fun h ↦ J₀.ne_zero (by
        rw [← coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn hc' hC)]
        change (I₀ : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h]; simp))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd0)).1
    let _ : Fintype (I₀ ⧸ I.submoduleOf I₀) := Fintype.ofFinite _
    let ζ := cNeZeroZetaInv γ' hGL hc' τ
    let α_dual : F := (n : F) * e / ((N : F) * C)
    let pre_J : ℂ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
      ∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))
    let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
      ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
        (-Complex.I * ((realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) +
          (realEmb w D : ℂ)))) ^ (1 / 2 : ℂ)
    (∑ y : I₀ ⧸ I.submoduleOf I₀,
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * (A * a)) : ℂ))) *
      (pre_J * ∑' u₀ : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
          (-1 / (ζ w : ℂ)) +
        2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) *
          (realEmb w ((r₁ : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a) : ℂ))))) =
    pre * ∑' x : 𝓞 F,
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) ^ 2 *
          (realEmb w (A / C) : ℂ) +
        2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) *
          (realEmb w b : ℂ) +
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
          ((τ w : ℂ) + (realEmb w (D / C) : ℂ)) -
        2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
          (realEmb w ((r₁ : F) + a) : ℂ) / (realEmb w C : ℂ))) := by
  intro A C D he0 hd0 N J₀ J I₀ I _ _ ζ α_dual pre_J pre
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd0
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hA1 : A ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show A = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀ from hA]
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * a₀, by push_cast; rfl⟩
  have hNa : (N : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha
    obtain ⟨p, hp, hpa⟩ := ha
    have : (N : F) * a = ((polDegree P e : F) * e⁻¹) * p := by
      rw [hpa]; simp only [N]; push_cast; field_simp [he0, hn0, hr0]
    rw [this]
    exact polDegree_mul_inv_e_P_le P he (FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self _ _) hp)
  obtain ⟨na, hna⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hNa
  have hAa_diff : (A - 1) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have heq : (A - 1) * a = ((4 * r : ℕ) : F) * (a₀ : F) * ((N : F) * a) := by
      rw [show A = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀ from hA]
      simp only [N]; push_cast; ring
    rw [heq]
    have h4r : ((4 * r : ℕ) : F) * (a₀ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((4 * r : ℕ) : 𝓞 F) * a₀, by push_cast; rfl⟩
    simpa [mul_one] using FractionalIdeal.mul_mem_mul h4r hNa
  have hsum_u₀ (y : I₀ ⧸ I.submoduleOf I₀) :=
    poisson_coset_u0_summable he.2.1 hn hN0 hGL hc' hdet' τ
      ((r₁ : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a)
  have hy_term (y : I₀ ⧸ I.submoduleOf I₀) (u₀ : 𝓞 F) :
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * (A * a)) : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
          (-1 / (ζ w : ℂ)) +
        2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) *
          (realEmb w ((r₁ : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a) : ℂ))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
          (-1 / (ζ w : ℂ)) +
        2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
          ((u₀ : F) / (N : F) + A * a)) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hid1 : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
          ((u₀ : F) / (N : F) + A * a)) : ℂ) =
        Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
            ((u₀ : F) / (N : F) + A * a)) : ℂ) := by
      rw [← Finset.mul_sum]; ring
    rw [hid1, ← mul_add, ← mul_add]; refine congrArg (Real.pi * Complex.I * ·) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [α_dual, map_add, map_mul, map_div₀, map_natCast, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]; ring
  have hy_split (y : I₀ ⧸ I.submoduleOf I₀) :
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * (A * a)) : ℂ))) *
      (pre_J * ∑' u₀ : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
          (-1 / (ζ w : ℂ)) +
        2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) *
          (realEmb w ((r₁ : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a) : ℂ)))) =
      pre_J * ∑' u₀ : 𝓞 F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
              2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
          (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
            (-1 / (ζ w : ℂ)) +
          2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
            ((u₀ : F) / (N : F) + A * a)) : ℂ)) := by
    rw [← mul_assoc, mul_comm _ pre_J, mul_assoc]; congr 1
    rw [← (hsum_u₀ y).tsum_mul_left]; exact tsum_congr (hy_term y)
  simp_rw [hy_split, ← Finset.mul_sum]
  have hsum_term (y : I₀ ⧸ I.submoduleOf I₀) : Summable (fun u₀ : 𝓞 F ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
          (-1 / (ζ w : ℂ)) +
        2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
          ((u₀ : F) / (N : F) + A * a)) : ℂ))) := by
    have hm := (hsum_u₀ y).mul_left (Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
          2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
      2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * (A * a)) : ℂ))))
    exact hm.congr (hy_term y)
  have hcomm : ∀ s : Finset (I₀ ⧸ I.submoduleOf I₀),
      (∑ y ∈ s, ∑' u₀ : 𝓞 F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
              2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
          (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
            (-1 / (ζ w : ℂ)) +
          2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
            ((u₀ : F) / (N : F) + A * a)) : ℂ))) =
      ∑' u₀ : 𝓞 F, ∑ y ∈ s,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
              2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
          (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
            (-1 / (ζ w : ℂ)) +
          2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
            ((u₀ : F) / (N : F) + A * a)) : ℂ)) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | @insert y s hys ih =>
      rw [Finset.sum_insert hys, ih,
        ← (hsum_term y).tsum_add (summable_sum fun z _ ↦ hsum_term z)]
      refine tsum_congr fun u₀ ↦ ?_; rw [Finset.sum_insert hys]
  rw [hcomm Finset.univ]
  simp_rw [← Finset.mul_sum]
  have horth (u₀ : 𝓞 F) :
      (∑ y : I₀ ⧸ I.submoduleOf I₀,
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) *
            ((u₀ : F) / (N : F) + A * a)) : ℂ))) =
      if (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
        then ((N ^ Module.finrank ℚ F : ℕ) : ℂ) else 0 := by
    have hu : (u₀ : F) / (N : F) + A * a ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F)⁻¹) := by
      rw [FractionalIdeal.mem_spanSingleton]
      obtain ⟨k, hk⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
        (by simpa [mul_one] using FractionalIdeal.mul_mem_mul hA1 hNa)
      refine ⟨u₀ + k, ?_⟩
      rw [Algebra.smul_def, map_add, show ((u₀ : 𝓞 F) : F) + (k : F) = (u₀ : F) + (N : F) * (A * a) by
        rw [show (k : F) = algebraMap (𝓞 F) F k from rfl, hk]; ring]
      field_simp [hNF]
    have hc := coset_add_char_orthog he hn hr hc' hC hu
    dsimp only [C, N]
    convert (tsum_fintype (L := SummationFilter.unconditional _) _).symm.trans hc
  simp_rw [horth]
  let mainTerm : 𝓞 F → ℂ := fun u₀ ↦
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
          2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ)) +
      (realEmb w (α_dual * (u₀ : F)) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) *
        (-1 / (ζ w : ℂ)) +
      2 * (realEmb w (α_dual * (u₀ : F)) : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ)))
  have hsum_main : Summable mainTerm := by
    have h0 := (poisson_coset_u0_summable he.2.1 hn hN0 hGL hc' hdet' τ ((r₁ : F) + a)).mul_left
      (Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ))))
    refine h0.congr fun u₀ ↦ ?_
    dsimp only [mainTerm]
    rw [← Complex.exp_add]; congr 1; rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ by ring)
  have hsum_ite : Summable (fun u₀ : 𝓞 F ↦
      if (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) then mainTerm u₀ else 0) :=
    Summable.of_norm_bounded hsum_main.norm fun u₀ ↦ by split_ifs <;> simp
  have hpull : (∑' u₀ : 𝓞 F, mainTerm u₀ *
        (if (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
          then ((N ^ Module.finrank ℚ F : ℕ) : ℂ) else 0)) =
      (∑' u₀ : 𝓞 F, if (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
        then mainTerm u₀ else 0) * ((N ^ Module.finrank ℚ F : ℕ) : ℂ) := by
    rw [← hsum_ite.tsum_mul_right]; exact tsum_congr fun u₀ ↦ by split_ifs <;> ring
  change pre_J * (∑' u₀ : 𝓞 F, mainTerm u₀ * _) = _
  rw [hpull, mul_comm _ ((N ^ Module.finrank ℚ F : ℕ) : ℂ), ← mul_assoc, mul_comm pre_J _]
  have hpre_eq : ((N ^ Module.finrank ℚ F : ℕ) : ℂ) * pre_J = pre := by
    have hJabs : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) =
        (N ^ Module.finrank ℚ F : ℕ) * FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp only [J, cosetJ, Units.val_mk0]
      rw [map_mul, FractionalIdeal.absNorm_span_singleton,
        show ((2 * r * n * polDegree P e : ℕ) : F) = algebraMap ℚ F (N : ℚ) by simp [N],
        Algebra.norm_algebraMap, abs_pow, abs_of_nonneg (Nat.cast_nonneg N)]
      push_cast; rfl
    have hprod_sqrt : ∏ w : InfinitePlace F,
        (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ)) =
        ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (-Complex.I * ((realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) +
            (realEmb w D : ℂ)))) ^ (1 / 2 : ℂ) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hcpos : 0 < (n : ℝ) * realEmb w e :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          (realEmb_pos_of_totallyPositive he.2.1 w)
      have hζw : (ζ w : ℂ) = -1 / (cNeZeroZeta γ' hGL hc' τ w : ℂ) := rfl
      have hzeta_w := (smul_eq_div_add_neg_inv_cNeZeroZetaInv hGL hc' hdet' τ w).2
      have hzw : (cNeZeroZeta γ' hGL hc' τ w : ℂ) =
          (realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) := by
        have hnz := UpperHalfPlane.ne_zero (cNeZeroZeta γ' hGL hc' τ w)
        have hzw' : -1 / (ζ w : ℂ) =
            (realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) := hzeta_w
        rwa [hζw, show -1 / (-1 / (cNeZeroZeta γ' hGL hc' τ w : ℂ)) =
          (cNeZeroZeta γ' hGL hc' τ w : ℂ) by field_simp [hnz]] at hzw'
      rw [hζw, ← Complex.ofReal_mul, neg_I_mul_pos_mul_neg_inv_cpow_neg_half hcpos, hzw]
    have hN_nz : ((N ^ Module.finrank ℚ F : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [pre, pre_J]; rw [hJabs, hprod_sqrt]; push_cast; field_simp [hN_nz]
  rw [hpre_eq]; congr 1
  let uMap : 𝓞 F → 𝓞 F := fun x ↦ -((N : 𝓞 F) * x + na)
  have huMap_inj : Function.Injective uMap := fun x₁ x₂ hx ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN0) (by simpa [uMap] using congrArg Neg.neg hx)
  have huMap_rng (u₀ : 𝓞 F) :
      (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ u₀ ∈ Set.range uMap := by
    have hiff : (u₀ : F) / (N : F) + A * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔
        (u₀ : F) / (N : F) + a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (u₀ : F) / (N : F) + A * a = ((u₀ : F) / (N : F) + a) + (A - 1) * a by ring]
      exact ⟨fun h ↦ by simpa using Submodule.sub_mem _ h hAa_diff,
        fun h ↦ Submodule.add_mem _ h hAa_diff⟩
    rw [hiff]; constructor
    · intro h; obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h
      refine ⟨-y, FaithfulSMul.algebraMap_injective (𝓞 F) F ?_⟩
      change algebraMap (𝓞 F) F (-((N : 𝓞 F) * (-y) + na)) = algebraMap (𝓞 F) F u₀
      simp only [map_neg, map_add, map_mul, map_natCast, hna, hy]; field_simp [hNF]; ring
    · rintro ⟨x, rfl⟩; refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-x, ?_⟩
      change algebraMap (𝓞 F) F (-x) = algebraMap (𝓞 F) F (-((N : 𝓞 F) * x + na)) / (N : F) + a
      simp only [map_neg, map_add, map_mul, map_natCast, hna]; field_simp [hNF]; ring
  rw [tsum_congr (g := (Set.range uMap).indicator mainTerm)
      (fun u₀ ↦ by simp only [huMap_rng u₀, Set.indicator_apply]),
    ← tsum_subtype (Set.range uMap) mainTerm, ← (Equiv.ofInjective uMap huMap_inj).tsum_eq]
  refine tsum_congr fun x ↦ congrArg Complex.exp (congrArg (Real.pi * Complex.I * ·)
    (Finset.sum_congr rfl fun w _ ↦ ?_))
  have hzeta_w := (smul_eq_div_add_neg_inv_cNeZeroZetaInv hGL hc' hdet' τ w).2
  simp only [ζ, C, D, Equiv.ofInjective_apply] at hzeta_w ⊢
  rw [hzeta_w]
  have huMap_w : (realEmb w (uMap x : F) : ℂ) = -(N : ℂ) * (realEmb w ((x : F) + a) : ℂ) := by
    have : (uMap x : F) = -(N : F) * ((x : F) + a) := by
      change algebraMap (𝓞 F) F (-((N : 𝓞 F) * x + na)) = -(N : F) * (algebraMap (𝓞 F) F x + a)
      simp only [map_neg, map_add, map_mul, map_natCast, hna]; ring
    rw [this]; simp only [map_neg, map_mul, map_natCast, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  have hew : (n : ℂ) * (realEmb w e : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (realEmb_pos_of_totallyPositive he.2.1 w).ne')
  have hcw : (realEmb w (γ' 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
  have hNw : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  simp only [α_dual, C, map_add, map_mul, map_div₀, map_natCast, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at huMap_w ⊢
  rw [huMap_w]; field_simp [hew, hcw, hNw]; ring

end PoissonCollapse

end Lib.HilbertModularForms.Geometry.Engine.GAGA
