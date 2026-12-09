module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetOrthog
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaQuadForm
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaPoissonCoset
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Finite Quadratic Module on `𝓞_F ⧸ I₀` and `rmThetaAb` Coset Poisson Expansion (`c ≠ 0`)

1. Constructs `thetaCosetQuadForm : FiniteQuadForm (𝓞 F ⧸ I₀)` with
   `q (mk r₁) = exp (π i ∑_w n e (A / C) r₁²)` and proves nondegeneracy via `A D - B C = 1`.
2. Expands `rmThetaAb e n a b (γ' • τ)` over `𝓞_F ≃ (𝓞_F ⧸ I₀) × (I₀ ⧸ I) × I`, applying
   `poisson_coset_term_split`, `fractionalIdeal_gaussian_poisson`, and `poisson_coset_y_collapse`.
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section QuadForm

omit [NumberField.IsTotallyReal F] in
theorem ne_mul_B_mem_dual {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e B : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ}
    (hB : B ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)) :
    (n : F) * e * B ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_singleton_mul] at hB
  obtain ⟨q, hq, hq_eq⟩ := hB
  have heq : (n : F) * e * B = ((8 * (r * r * n * n) * polDegree P e : ℕ) : F) * (e * q) := by
    rw [hq_eq]; push_cast; ring
  have heq_mem : e * q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul he.1 hq
    rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
  rw [heq]; simpa only [one_mul] using FractionalIdeal.mul_mem_mul
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨((8 * (r * r * n * n) * polDegree P e : ℕ) : 𝓞 F), by norm_cast⟩) heq_mem

theorem coset_q_wellDef {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    {γ' : GL (Fin 2) F} (hc' : γ' 1 0 ≠ 0) {a₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
    (x y : 𝓞 F)
    (hxy : (x - y : 𝓞 F) ∈ ((cosetJ0 e (γ' 1 0) n (ne_zero_of_isTotallyPositive he.2.1) hn hc' :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ)) =
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (y : F) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ)) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1; have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set d : 𝓞 F := x - y
  have hd_J0 : (d : F) ∈ (cosetJ0 e (γ' 1 0) n he0 hn hc' : FractionalIdeal (𝓞 F)⁰ F) := hxy
  have hd_dual : ((n : F) * e / γ' 1 0) * (d : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [cosetJ0, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hd_J0
    obtain ⟨δ, hδ, hδ_eq⟩ := hd_J0
    rwa [show ((n : F) * e / γ' 1 0) * (d : F) = δ by rw [hδ_eq]; field_simp [he0, hn0, hc']]
  have hd_half : (d : F) / 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h8 := cosetJ0_le_eight_r_sq he hn hc' hC hd_J0
    rw [FractionalIdeal.mem_spanSingleton] at h8; obtain ⟨q, hq⟩ := h8
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((4 * (r * r) : ℕ) : 𝓞 F) * q, ?_⟩
    rw [← hq, Algebra.smul_def]; simp only [map_mul, map_natCast]; push_cast; ring
  have hA1 : γ' 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hA]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * a₀, by push_cast; rfl⟩
  let t : F := (((n : F) * e / γ' 1 0) * (d : F)) * (γ' 0 0 * ((y : F) + (d : F) / 2))
  have ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hy1 : (y : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨y, rfl⟩
    have hfac : γ' 0 0 * ((y : F) + (d : F) / 2) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa only [mul_one] using FractionalIdeal.mul_mem_mul hA1 (Submodule.add_mem _ hy1 hd_half)
    simpa only [mul_one] using FractionalIdeal.mul_mem_mul hd_dual hfac
  conv_rhs => rw [← mul_one (Complex.exp _), ← exp_pi_I_two_trace_eq_one' ht, ← Complex.exp_add]
  congr 1; rw [← mul_add]; refine congrArg (Real.pi * Complex.I * ·) ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hx_eq : (x : F) = (y : F) + (d : F) := by simp [d]
  have hcw : (realEmb w (γ' 1 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
  rw [hx_eq]; dsimp only [t]
  simp only [map_add, map_mul, map_div₀, map_natCast, map_ofNat, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  field_simp [hcw]; ring

/-- Nondegenerate finite quadratic form `q (mk r₁) = exp(π i ∑_w n e (A/C) r₁²)` on `𝓞_F ⧸ I₀`. -/
def thetaCosetQuadForm {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    {γ' : GL (Fin 2) F} (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1)
    {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) :
    let I₀ : Ideal (𝓞 F) := ((cosetJ0 e (γ' 1 0) n (ne_zero_of_isTotallyPositive he.2.1) hn hc' :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
    FiniteQuadForm (𝓞 F ⧸ I₀) := by
  intro I₀
  let qRaw : 𝓞 F → ℂ := fun x ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
    ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ))
  let qQuot : (𝓞 F ⧸ I₀) → ℂ := Quotient.lift qRaw fun x y hrel ↦
    coset_q_wellDef he hn hc' hA hC x y ((Submodule.quotientRel_def I₀).mp hrel)
  have hq_mk (x : 𝓞 F) : qQuot (Ideal.Quotient.mk I₀ x) = qRaw x := rfl
  have hb_mk (x y : 𝓞 F) :
      qQuot (Ideal.Quotient.mk I₀ x + Ideal.Quotient.mk I₀ y) /
        (qQuot (Ideal.Quotient.mk I₀ x) * qQuot (Ideal.Quotient.mk I₀ y)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ)) := by
    rw [← map_add, hq_mk, hq_mk, hq_mk]; dsimp only [qRaw]; rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1
    rw [← mul_add, ← mul_sub, show 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ) by rw [← Finset.mul_sum]; ring]
    refine congrArg (Real.pi * Complex.I * ·) ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, map_mul, map_div₀, map_natCast, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]; ring
  refine
    { q := qQuot
      q_zero := by change qQuot (Ideal.Quotient.mk I₀ 0) = 1; rw [hq_mk]; simp [qRaw]
      q_neg := fun u ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
        rw [← map_neg, hq_mk, hq_mk]; simp [qRaw]
      q_norm := fun u ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
        rw [hq_mk]; dsimp only [qRaw]
        have harg : Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ) =
            ((Real.pi * ∑ w : InfinitePlace F, (n : ℝ) * realEmb w e * realEmb w (x : F) ^ 2 *
              realEmb w (γ' 0 0 / γ' 1 0) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      b_add_left := fun u₁ u₂ v ↦ by
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective u₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective u₂
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [← map_add, hb_mk, hb_mk, hb_mk, ← Complex.exp_add]; congr 1
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg (2 * Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
        simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
      b_nondeg := fun u hu ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u; rw [Ideal.Quotient.eq_zero_iff_mem]
        have hdual_A : ((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun s hs ↦ ?_
          obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hs
          have h1 := hu (Ideal.Quotient.mk I₀ y); rw [hb_mk] at h1
          have hsum : (∑ w : InfinitePlace F,
              (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ)) =
              ((Algebra.trace ℚ F (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℚ) : ℂ) := by
            rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, Complex.ofReal_ratCast]
          rw [hsum, show 2 * Real.pi * Complex.I *
              ((Algebra.trace ℚ F (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℚ) : ℂ) =
              ((Algebra.trace ℚ F (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℚ) : ℂ) *
              (2 * Real.pi * Complex.I) by ring, Complex.exp_eq_one_iff] at h1
          obtain ⟨k, hk⟩ := h1
          have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
          have hk_rat : Algebra.trace ℚ F (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) = (k : ℚ) := by
            exact_mod_cast mul_right_cancel₀ h2pi hk
          exact ⟨k, by simpa [Algebra.traceForm_apply] using hk_rat.symm⟩
        have hD1 : γ' 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [hD]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
            ⟨1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * d₀, by push_cast; rfl⟩
        have hdual_AD : (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F)) * γ' 1 1 ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          simpa only [mul_one] using FractionalIdeal.mul_mem_mul hdual_A hD1
        have hdual_B : ((n : F) * e * γ' 0 1) * (x : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          simpa only [mul_one] using FractionalIdeal.mul_mem_mul (ne_mul_B_mem_dual he hB)
            ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩)
        have hdet_eq : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
          rw [← Matrix.det_fin_two (γ' : Matrix (Fin 2) (Fin 2) F)]; exact hdet'
        have hdual_x : ((n : F) * e / γ' 1 0) * (x : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have heq : ((n : F) * e / γ' 1 0) * (x : F) =
              (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F)) * γ' 1 1 - ((n : F) * e * γ' 0 1) * (x : F) := by
            rw [show (n : F) * e / γ' 1 0 * (x : F) = (n : F) * e * (x : F) * 1 / γ' 1 0 by ring, ← hdet_eq]
            field_simp [hc']
          rw [heq]; exact Submodule.sub_mem _ hdual_AD hdual_B
        show (x : F) ∈ (cosetJ0 e (γ' 1 0) n (ne_zero_of_isTotallyPositive he.2.1) hn hc' : FractionalIdeal (𝓞 F)⁰ F)
        simp only [cosetJ0, Units.val_mk0, FractionalIdeal.mem_singleton_mul]
        refine ⟨((n : F) * e / γ' 1 0) * (x : F), hdual_x, ?_⟩
        field_simp [ne_zero_of_isTotallyPositive he.2.1, Nat.cast_ne_zero.mpr hn, hc'] }

theorem thetaCosetQuadForm_q_mk {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    {γ' : GL (Fin 2) F} (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1) {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) (x : 𝓞 F) :
    (thetaCosetQuadForm he hn hc' hdet' hA hD hB hC).q (Ideal.Quotient.mk _ x) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) ^ 2 *
          (realEmb w (γ' 0 0 / γ' 1 0) : ℂ)) := rfl

theorem thetaCosetQuadForm_b_mk {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    {γ' : GL (Fin 2) F} (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1) {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) (x y : 𝓞 F) :
    (thetaCosetQuadForm he hn hc' hdet' hA hD hB hC).b
        (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ)) := by
  change (thetaCosetQuadForm he hn hc' hdet' hA hD hB hC).q (Ideal.Quotient.mk _ (x + y)) / _ = _
  rw [thetaCosetQuadForm_q_mk, thetaCosetQuadForm_q_mk, thetaCosetQuadForm_q_mk,
    ← Complex.exp_add, ← Complex.exp_sub]; congr 1
  rw [← mul_add, ← mul_sub, show 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ) =
    Real.pi * Complex.I * ∑ w : InfinitePlace F,
      2 * (realEmb w (((n : F) * e * (γ' 0 0 / γ' 1 0)) * (x : F) * (y : F)) : ℂ) by rw [← Finset.mul_sum]; ring]
  refine congrArg (Real.pi * Complex.I * ·) ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_add, map_mul, map_div₀, map_natCast, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]; ring

end QuadForm

section CosetExpand

/-- Two-stage coset decomposition + Poisson summation + `y`-collapse of `rmThetaAb e n a b (γ' • τ)`. -/
theorem rmThetaAb_cNeZero_coset_expand {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F) (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1) {a₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
    (τ : HilbertHalfSpace F) :
    let A := γ' 0 0; let C := γ' 1 0; let D := γ' 1 1
    let he0 := ne_zero_of_isTotallyPositive he.2.1; let J₀ := cosetJ0 e C n he0 hn hc'
    let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
    let _ : Finite (𝓞 F ⧸ I₀) := finite_idealQuot (fun h ↦ J₀.ne_zero (by
      rw [← coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn hc' hC)]
      change (I₀ : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h]; simp))
    let _ : Fintype (𝓞 F ⧸ I₀) := Fintype.ofFinite _
    let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
      ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
        (-Complex.I * ((realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)))) ^ (1 / 2 : ℂ)
    rmThetaAb e n a b (γ' • τ) =
      pre * ∑ q : 𝓞 F ⧸ I₀, ∑' x : 𝓞 F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((n : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ) ^ 2 *
            (realEmb w (A / C) : ℂ) +
          2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ) *
            (realEmb w b : ℂ) +
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
            ((τ w : ℂ) + (realEmb w (D / C) : ℂ)) -
          2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
            (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ) / (realEmb w C : ℂ))) := by
  intro A C D he0 J₀ I₀ _ _ pre
  have hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  let N : ℕ := 2 * r * n * polDegree P e
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd0
  let J := cosetJ P e C n r he0 hn hr hd0 hc'
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)} * I₀
  have hI₀_coe : (I₀ : FractionalIdeal (𝓞 F)⁰ F) = (J₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn hc' hC)
  have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) = (J : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [I, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      hI₀_coe, J, cosetJ, Units.val_mk0, map_natCast, N]; rfl
  have hI_le : I ≤ I₀ := Ideal.mul_le_right
  have hI₀0 : I₀ ≠ 0 := fun h ↦ J₀.ne_zero (by rw [← hI₀_coe, h]; simp)
  have _ : Finite (I₀ ⧸ I.submoduleOf I₀) := (card_subIdealQuot hI₀0 hN0).1
  let _ : Fintype (I₀ ⧸ I.submoduleOf I₀) := Fintype.ofFinite _
  let e1 := idealQuotSplitEquiv I₀; let e2 := subIdealQuotSplitEquiv hI_le
  let f : 𝓞 F → ℂ := rmThetaTerm e n (γ' • τ) a (fun w ↦ (realEmb w b : ℂ))
  have hf_sum : Summable f := summable_rmThetaTerm he.2.1 hn (γ' • τ) a _
  have hsum1 : Summable (fun p : (𝓞 F ⧸ I₀) × I₀ ↦ f (e1 p)) := hf_sum.comp_injective e1.injective
  rw [rmThetaAb, rmClassicalTheta, ← e1.tsum_eq]
  rw [hsum1.tsum_prod, tsum_fintype (L := SummationFilter.unconditional _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsum_q : Summable (fun m : I₀ ↦ f (e1 (q, m))) :=
    hf_sum.comp_injective fun _ _ h ↦ congrArg Prod.snd (e1.injective h)
  have hsum2 : Summable (fun p : (I₀ ⧸ I.submoduleOf I₀) × I ↦ f (e1 (q, e2 p))) :=
    hsum_q.comp_injective e2.injective
  rw [← e2.tsum_eq, hsum2.tsum_prod, tsum_fintype (L := SummationFilter.unconditional _)]
  have hinner (y : I₀ ⧸ I.submoduleOf I₀) :
      (∑' z : I, f (e1 (q, e2 (y, z)))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
            2 * (realEmb w (((Quotient.out q : 𝓞 F) : F) + a) : ℂ) * (realEmb w b : ℂ)) +
        2 * (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * (A * a)) : ℂ))) *
      ((((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
        ∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) *
          (cNeZeroZetaInv γ' hGL hc' τ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ∑' u₀ : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (((n : F) * e / ((N : F) * C)) * (u₀ : F)) : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (-1 / (cNeZeroZetaInv γ' hGL hc' τ w : ℂ)) +
          2 * (realEmb w (((n : F) * e / ((N : F) * C)) * (u₀ : F)) : ℂ) *
            (realEmb w (((Quotient.out q : 𝓞 F) : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a) : ℂ)))) := by
    have hsplit_z (z : I) := by
      have he_val : e1 (q, e2 (y, z)) = Quotient.out q + (Quotient.out y : I₀).1 + z.1 := by
        simp [e1, e2, idealQuotSplitEquiv, subIdealQuotSplitEquiv, add_assoc]
      have hzJ : (z.1 : F) ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← hI_coe]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨z.1, z.2, rfl⟩
      have h := poisson_coset_term_split he hn hr hGL hc' hdet' hA hC ha hb τ
        (Quotient.out q) (Quotient.out y : I₀).1 z.1 (Quotient.out y : I₀).2 hzJ
      rw [← he_val] at h
      exact h
    dsimp only [f]; simp_rw [hsplit_z]; rw [tsum_mul_left]; congr 1
    let eIJ : I ≃ (J : Submodule (𝓞 F) F) :=
      { toFun := fun z ↦ ⟨(z.1 : F), by rw [← hI_coe]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨z.1, z.2, rfl⟩⟩
        invFun := fun x ↦
          let hx : (x.1 : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by rw [hI_coe]; exact x.2
          ⟨((FractionalIdeal.mem_coeIdeal _).mp hx).choose, ((FractionalIdeal.mem_coeIdeal _).mp hx).choose_spec.1⟩
        left_inv := fun z ↦ Subtype.ext <| FaithfulSMul.algebraMap_injective (𝓞 F) F <|
          ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨z.1, z.2, rfl⟩)).choose_spec.2
        right_inv := fun x ↦ Subtype.ext <| by
          have hx : (x.1 : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by rw [hI_coe]; exact x.2
          exact ((FractionalIdeal.mem_coeIdeal _).mp hx).choose_spec.2 }
    let gJ : ↥(J : Submodule (𝓞 F) F) → ℂ := fun z ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          (realEmb w ((z : F) + (((Quotient.out q : 𝓞 F) : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a)) : ℂ) ^ 2 *
          (cNeZeroZetaInv γ' hGL hc' τ w : ℂ))
    trans (∑' z : (J : Submodule (𝓞 F) F), gJ z)
    · exact eIJ.tsum_eq gJ
    · rw [fractionalIdeal_gaussian_poisson J he.2.1 hn (cNeZeroZetaInv γ' hGL hc' τ)
        (((Quotient.out q : 𝓞 F) : F) + (((Quotient.out y : I₀) : 𝓞 F) : F) + a)]
      congr 1
      · push_cast; rfl
      · let α_dual : F := (n : F) * e / ((N : F) * C)
        have hα0 : α_dual ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0)
          (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) hc')
        have hdual_eq := dual_cosetJ_eq P he0 hn hr hd0 hc'
        let eDualFn : 𝓞 F → (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
          fun u₀ ↦ ⟨α_dual * (u₀ : F), by
            change α_dual * (u₀ : F) ∈ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F)
            rw [hdual_eq, FractionalIdeal.mem_spanSingleton]
            exact ⟨u₀, by rw [Algebra.smul_def, mul_comm]⟩⟩
        have heDual_bij : Function.Bijective eDualFn :=
          ⟨fun u₁ u₂ h ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F
            (mul_left_cancel₀ hα0 (congrArg Subtype.val h)),
           fun ξ ↦ by
            have hξ : (ξ.1 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ α_dual := by
              rw [← hdual_eq]; exact ξ.2
            rw [FractionalIdeal.mem_spanSingleton] at hξ
            obtain ⟨u₀, hu₀⟩ := hξ
            exact ⟨u₀, Subtype.ext (by rw [← hu₀, Algebra.smul_def, mul_comm])⟩⟩
        rw [← (Equiv.ofBijective eDualFn heDual_bij).tsum_eq]; rfl
  simp_rw [hinner]
  exact poisson_coset_y_collapse he hn hr hGL hc' hdet' hA hC ha b τ (Quotient.out q)

end CosetExpand

end Lib.HilbertModularForms.Geometry.Engine.GAGA
