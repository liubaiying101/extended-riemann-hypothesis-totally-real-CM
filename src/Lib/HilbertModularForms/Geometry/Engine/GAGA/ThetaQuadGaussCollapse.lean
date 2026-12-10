module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadForm
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.Tactic.Lemma

/-!
# Shifted Gauss-Sum Collapse for `rmThetaAb` (`c ≠ 0`)

Starting from `rmThetaAb_cNeZero_coset_expand`, proves `rmThetaAb_cNeZero_eq_gauss_mul`:
interchanging the finite `𝓞_F ⧸ I₀` sum with `∑' x : 𝓞_F`, shifting `r₁ = u + D x`, factoring
out `rmThetaTerm e n τ a b x`, collapsing the shifted Gauss sum on `thetaCosetQuadForm`, and
cancelling the constant phase identically to `1` via `(A + D - 2) - A D² (A - 1)² = -(A D - 1)(D (A - 1)² + A - 2)`.
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section Helpers

private lemma postTerm_summable {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (A C D a b : F) (τ : HilbertHalfSpace F) (r₁ : 𝓞 F) :
    Summable (fun x : 𝓞 F ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ) +
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
        ((τ w : ℂ) + (realEmb w (D / C) : ℂ)) -
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
        (realEmb w ((r₁ : F) + a) : ℂ) / (realEmb w C : ℂ)))) := by
  refine Summable.of_norm_bounded (summable_rmThetaTerm he hn τ a 0).norm fun x ↦ ?_
  rw [Complex.norm_exp, rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul,
    Complex.I_mul_re, Complex.im_sum, mul_neg, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
    Complex.im_sum, mul_neg]
  refine le_of_eq (congrArg Real.exp (congrArg Neg.neg (congrArg (Real.pi * ·)
    (Finset.sum_congr rfl fun w _ ↦ ?_))))
  have heq : (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ) +
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
        ((τ w : ℂ) + (realEmb w (D / C) : ℂ)) -
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
        (realEmb w ((r₁ : F) + a) : ℂ) / (realEmb w C : ℂ)) =
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ w : ℂ) +
      (((n : ℝ) * realEmb w e * realEmb w ((r₁ : F) + a) ^ 2 * realEmb w (A / C) +
        2 * ((n : ℝ) * realEmb w e) * realEmb w ((r₁ : F) + a) * realEmb w b +
        (n : ℝ) * realEmb w e * realEmb w ((x : F) + a) ^ 2 * realEmb w (D / C) -
        2 * ((n : ℝ) * realEmb w e) * realEmb w ((x : F) + a) * realEmb w ((r₁ : F) + a) /
          realEmb w C : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.add_im, Complex.ofReal_im, add_zero]
  simp only [Pi.zero_apply, mul_zero, add_zero, mul_assoc]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma mem_one_of_mul_inv {u v : F} (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : u * v ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  simpa only [mul_one] using FractionalIdeal.mul_mem_mul hu hv

omit [NumberField.IsTotallyReal F] in
private lemma mem_dual_of_mul_one {d u : F}
    (hd : d ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    d * u ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  simpa only [mul_one] using FractionalIdeal.mul_mem_mul hd hu

private lemma congruence_integrality {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
    {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1) :
    ((γ' 0 0 - 1) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    (γ' 1 0 * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * γ' 0 1 / 2 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * γ' 0 1 * a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * (γ' 1 1 - 1) * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * γ' 0 1 * a ^ 2 / 2 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * γ' 1 0 * b ^ 2 / 2 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
    ((n : F) * e * (γ' 0 0 - 1) * a * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn; have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha hb
  obtain ⟨p, hp, hpa⟩ := ha; obtain ⟨d₁, hd₁, hdb⟩ := hb
  rw [FractionalIdeal.mem_singleton_mul] at hB hC
  obtain ⟨q, hq, hq_eq⟩ := hB; obtain ⟨c₁, hc₁, hc₁_eq⟩ := hC
  have hpol_p : ((polDegree P e : F) * e⁻¹) * p ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    polDegree_mul_inv_e_P_le P he (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hp)
  have hpq : p * q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul hp hq
    rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
  have hc₁d₁ : c₁ * d₁ ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul hc₁ hd₁
    rwa [mul_assoc, inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one] at hm
  have hpol_c₁d₁ : ((polDegree P e : F) * e⁻¹) * (c₁ * d₁) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    polDegree_mul_inv_e_P_le P he (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hc₁d₁)
  have heq_dual : e * q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul he.1 hq
    rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
  have hnat (k : ℕ) : (k : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨(k : 𝓞 F), by norm_cast⟩
  have ha0 : (a₀ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨a₀, rfl⟩
  have hd0' : (d₀ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨d₀, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (γ' 0 0 - 1) * a = ((4 * r : ℕ) : F) * (a₀ : F) * (((polDegree P e : F) * e⁻¹) * p) by
      rw [hA, hpa]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_one_of_mul_inv (mem_one_of_mul_inv (hnat _) ha0) hpol_p
  · rw [show γ' 1 0 * b = ((4 * r : ℕ) : F) * (((polDegree P e : F) * e⁻¹) * (c₁ * d₁)) by
      rw [hc₁_eq, hdb]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_one_of_mul_inv (hnat _) hpol_c₁d₁
  · rw [show (n : F) * e * γ' 0 1 / 2 = (e * q) * ((4 * (r * r * n * n) * polDegree P e : ℕ) : F) by
      rw [hq_eq]; push_cast; ring]
    exact mem_dual_of_mul_one heq_dual (hnat _)
  · rw [show (n : F) * e * γ' 0 1 * a = (p * q) * ((4 * r * n * polDegree P e : ℕ) : F) by
      rw [hq_eq, hpa]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_dual_of_mul_one hpq (hnat _)
  · rw [show (n : F) * e * (γ' 1 1 - 1) * b = d₁ * (((4 * r * n * polDegree P e : ℕ) : F) * (d₀ : F)) by
      rw [hD, hdb]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_dual_of_mul_one hd₁ (mem_one_of_mul_inv (hnat _) hd0')
  · rw [show (n : F) * e * γ' 0 1 * a ^ 2 / 2 = (p * q) * (((polDegree P e : F) * e⁻¹) * p) by
      rw [hq_eq, hpa]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_dual_of_mul_one hpq hpol_p
  · rw [show (n : F) * e * γ' 1 0 * b ^ 2 / 2 = d₁ * (((polDegree P e : F) * e⁻¹) * (c₁ * d₁)) by
      rw [hc₁_eq, hdb]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_dual_of_mul_one hd₁ hpol_c₁d₁
  · rw [show (n : F) * e * (γ' 0 0 - 1) * a * b =
        d₁ * ((2 : ℕ) : F) * (a₀ : F) * (((polDegree P e : F) * e⁻¹) * p) by
      rw [hA, hpa, hdb]; push_cast; field_simp [he0, hn0, hr0]; ring]
    exact mem_dual_of_mul_one (mem_dual_of_mul_one (mem_dual_of_mul_one hd₁ (hnat 2)) ha0) hpol_p

private lemma postTerm_wellDef_mod_I0 {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} (hc' : γ' 1 0 ≠ 0) {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
    (τ : HilbertHalfSpace F) (r₁ r₁' x : 𝓞 F)
    (hdiff : (r₁ - r₁' : 𝓞 F) ∈ ((cosetJ0 e (γ' 1 0) n (ne_zero_of_isTotallyPositive he.2.1) hn hc' :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ) +
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ) +
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
        ((τ w : ℂ) + (realEmb w (γ' 1 1 / γ' 1 0) : ℂ)) -
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
        (realEmb w ((r₁ : F) + a) : ℂ) / (realEmb w (γ' 1 0) : ℂ))) =
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁' : F) + a) : ℂ) ^ 2 * (realEmb w (γ' 0 0 / γ' 1 0) : ℂ) +
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁' : F) + a) : ℂ) * (realEmb w b : ℂ) +
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 *
        ((τ w : ℂ) + (realEmb w (γ' 1 1 / γ' 1 0) : ℂ)) -
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
        (realEmb w ((r₁' : F) + a) : ℂ) / (realEmb w (γ' 1 0) : ℂ))) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1; have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ⟨hAa, hCb, _, _, _, _, _, _⟩ := congruence_integrality he hn hr hA hD hB hC ha hb
  set d : 𝓞 F := r₁ - r₁'
  have hd_J0 : (d : F) ∈ (cosetJ0 e (γ' 1 0) n he0 hn hc' : FractionalIdeal (𝓞 F)⁰ F) := hdiff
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
  let t : F := (((n : F) * e / γ' 1 0) * (d : F)) *
    (γ' 0 0 * ((r₁' : F) + (d : F) / 2) + (γ' 0 0 - 1) * a + γ' 1 0 * b - (x : F))
  have ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hr1 : (r₁' : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r₁', rfl⟩
    have hx1 : (x : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
    exact mem_dual_of_mul_one hd_dual (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (mem_one_of_mul_inv hA1 (Submodule.add_mem _ hr1 hd_half)) hAa) hCb) hx1)
  conv_rhs => rw [← mul_one (Complex.exp _), ← exp_pi_I_two_trace_eq_one' ht, ← Complex.exp_add]
  congr 1; rw [← mul_add]; refine congrArg (Real.pi * Complex.I * ·) ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hr_eq : (r₁ : F) = (r₁' : F) + (d : F) := by simp [d]
  have hcw : (realEmb w (γ' 1 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
  rw [hr_eq]; dsimp only [t]
  simp only [map_add, map_sub, map_mul, map_div₀, map_natCast, map_ofNat, map_one, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  field_simp [hcw]; ring

end Helpers

section GaussCollapse

/-- **Complete `c ≠ 0` Gauss-sum factorization of `rmThetaAb`:**
`rmThetaAb e n a b (γ' • τ) = (pre * ∑ u : 𝓞_F ⧸ I₀, F_Q.q u) * rmThetaAb e n a b τ`,
with multiplier completely independent of `(a, b)`. -/
theorem rmThetaAb_cNeZero_eq_gauss_mul {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ' : GL (Fin 2) F} (hGL : γ' ∈ GL2Plus F) (hc' : γ' 1 0 ≠ 0) (hdet' : (γ'.det : F) = 1)
    {a₀ d₀ : 𝓞 F}
    (hA : γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀)
    (hD : γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀)
    (hB : γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1))
    (hC : γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
    (τ : HilbertHalfSpace F) :
    let C := γ' 1 0; let D := γ' 1 1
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
      (pre * ∑ u : 𝓞 F ⧸ I₀, (thetaCosetQuadForm he hn hc' hdet' hA hD hB hC).q u) *
        rmThetaAb e n a b τ := by
  intro C D he0 J₀ I₀ _ _ pre
  set A := γ' 0 0; set B := γ' 0 1
  let F_Q := thetaCosetQuadForm he hn hc' hdet' hA hD hB hC
  have hdet_eq : A * D - B * C = 1 := by
    rw [← Matrix.det_fin_two (γ' : Matrix (Fin 2) (Fin 2) F)]; exact hdet'
  have ⟨hAa, hCb, hneB2, hneBa, hneDb, hneBa2, hneCb2, hneAab⟩ :=
    congruence_integrality he hn hr hA hD hB hC ha hb
  let aInt : 𝓞 F := 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * a₀
  let dInt : 𝓞 F := 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : 𝓞 F) * d₀
  have haInt : (aInt : F) = A := by dsimp only [aInt]; rw [hA]; push_cast; rfl
  have hdInt : (dInt : F) = D := by dsimp only [dInt, D]; rw [hD]; push_cast; rfl
  have hA1 : A ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨aInt, haInt⟩
  have hD1 : D ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨dInt, hdInt⟩
  obtain ⟨t₀, ht₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (mem_one_of_mul_inv hD1 (Submodule.add_mem _ hAa hCb))
  have ht₀_eq : (t₀ : F) = D * ((A - 1) * a + C * b) := ht₀
  let postTerm : 𝓞 F → 𝓞 F → ℂ := fun r₁ x ↦
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ) +
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((r₁ : F) + a) : ℂ) * (realEmb w b : ℂ) +
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 * ((τ w : ℂ) + (realEmb w (D / C) : ℂ)) -
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) *
        (realEmb w ((r₁ : F) + a) : ℂ) / (realEmb w C : ℂ)))
  rw [rmThetaAb_cNeZero_coset_expand he hn hr hGL hc' hdet' hA hC ha hb τ]
  have hsum_q (q : 𝓞 F ⧸ I₀) : Summable (fun x : 𝓞 F ↦ postTerm (Quotient.out q) x) :=
    postTerm_summable he.2.1 hn A C D a b τ (Quotient.out q)
  have hcomm : ∀ s : Finset (𝓞 F ⧸ I₀),
      (∑ q ∈ s, ∑' x : 𝓞 F, postTerm (Quotient.out q) x) =
      ∑' x : 𝓞 F, ∑ q ∈ s, postTerm (Quotient.out q) x := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | @insert q s hqs ih =>
      rw [Finset.sum_insert hqs, ih, ← (hsum_q q).tsum_add (summable_sum fun q' _ ↦ hsum_q q')]
      refine tsum_congr fun x ↦ ?_; rw [Finset.sum_insert hqs]
  change pre * (∑ q : 𝓞 F ⧸ I₀, ∑' x : 𝓞 F, postTerm (Quotient.out q) x) = _
  rw [hcomm Finset.univ]
  have hterm_factor (x u₀ : 𝓞 F) :
      postTerm (u₀ + dInt * x) x =
      rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x *
        (F_Q.q (Ideal.Quotient.mk I₀ u₀) * F_Q.b (Ideal.Quotient.mk I₀ u₀) (Ideal.Quotient.mk I₀ t₀) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ))) := by
    let tx : F := ((n : F) * e * B / 2) * (D * (x : F) ^ 2) + ((n : F) * e * B) * ((x : F) * (u₀ : F)) +
      ((n : F) * e * B * a) * (x : F) + ((n : F) * e * (D - 1) * b) * (x : F) -
      ((n : F) * e * B) * ((u₀ : F) * ((A - 1) * a + C * b))
    have htx : tx ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hx1 : (x : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
      have hu1 : (u₀ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨u₀, rfl⟩
      have hneB := ne_mul_B_mem_dual he hB
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (mem_dual_of_mul_one hneB2 (mem_one_of_mul_inv hD1 (by rw [sq]; exact mem_one_of_mul_inv hx1 hx1)))
        (mem_dual_of_mul_one hneB (mem_one_of_mul_inv hx1 hu1)))
        (mem_dual_of_mul_one hneBa hx1)) (mem_dual_of_mul_one hneDb hx1))
        (mem_dual_of_mul_one hneB (mem_one_of_mul_inv hu1 (Submodule.add_mem _ hAa hCb)))
    rw [thetaCosetQuadForm_q_mk, thetaCosetQuadForm_b_mk]
    dsimp only [postTerm, rmThetaTerm]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    conv_rhs => rw [← mul_one (Complex.exp _), ← exp_pi_I_two_trace_eq_one' htx, ← Complex.exp_add]
    congr 1; have h2pi : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e * (A / C)) * (u₀ : F) * (t₀ : F)) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * (realEmb w (((n : F) * e * (A / C)) * (u₀ : F) * (t₀ : F)) : ℂ) := by rw [← Finset.mul_sum]; ring
    rw [h2pi, ← mul_add, ← mul_add, ← mul_add, ← mul_add]; refine congrArg (Real.pi * Complex.I * ·) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcw : (realEmb w C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
    have hdetw : (realEmb w A : ℂ) * (realEmb w D : ℂ) - (realEmb w B : ℂ) * (realEmb w C : ℂ) = 1 := by
      have h := congrArg (fun z : F ↦ (realEmb w z : ℂ)) hdet_eq
      simpa only [map_sub, map_mul, map_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one] using h
    have hB_eq : (realEmb w B : ℂ) = ((realEmb w A : ℂ) * (realEmb w D : ℂ) - 1) / (realEmb w C : ℂ) := by
      rw [eq_div_iff hcw]; linear_combination -hdetw
    have hud : ((u₀ + dInt * x : 𝓞 F) : F) = (u₀ : F) + D * (x : F) := by simp only [map_add, map_mul, hdInt]
    rw [hud]; dsimp only [tx]; rw [ht₀_eq, show γ' 0 0 = A from rfl, show γ' 1 0 = C from rfl]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_natCast, map_ofNat, map_one,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [hB_eq]; field_simp [hcw]; ring
  have hconst_cancel :
      (F_Q.q (Ideal.Quotient.mk I₀ t₀))⁻¹ *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ)) = 1 := by
    let tc : F := -(((n : F) * e * B * a ^ 2 / 2) * (D * (A - 1) ^ 2 + A - 2) +
      ((n : F) * e * C * b ^ 2 / 2) * (A * D ^ 2) + ((n : F) * e * (A - 1) * a * b) * (A * D ^ 2))
    have htc : tc ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hAD2 : A * D ^ 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_one_of_mul_inv hA1 (by rw [sq]; exact mem_one_of_mul_inv hD1 hD1)
      have hA1m : A - 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.sub_mem _ hA1 (FractionalIdeal.one_mem_one _)
      have hpoly : D * (A - 1) ^ 2 + A - 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        Submodule.sub_mem _ (Submodule.add_mem _ (mem_one_of_mul_inv hD1
          (by rw [sq]; exact mem_one_of_mul_inv hA1m hA1m)) hA1)
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2, by norm_cast⟩)
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (mem_dual_of_mul_one hneBa2 hpoly) (mem_dual_of_mul_one hneCb2 hAD2)) (mem_dual_of_mul_one hneAab hAD2))
    rw [thetaCosetQuadForm_q_mk, ← Complex.exp_neg, ← Complex.exp_add, ← exp_pi_I_two_trace_eq_one' htc]; congr 1
    rw [show -(Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (t₀ : F) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ)) +
        Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ) =
        Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ) -
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (t₀ : F) : ℂ) ^ 2 * (realEmb w (A / C) : ℂ)) by
      rw [Finset.sum_sub_distrib]; ring]
    refine congrArg (Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    have hcw : (realEmb w C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
    have hdetw : (realEmb w A : ℂ) * (realEmb w D : ℂ) - (realEmb w B : ℂ) * (realEmb w C : ℂ) = 1 := by
      have h := congrArg (fun z : F ↦ (realEmb w z : ℂ)) hdet_eq
      simpa only [map_sub, map_mul, map_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one] using h
    have hB_eq : (realEmb w B : ℂ) = ((realEmb w A : ℂ) * (realEmb w D : ℂ) - 1) / (realEmb w C : ℂ) := by
      rw [eq_div_iff hcw]; linear_combination -hdetw
    dsimp only [tc]; rw [ht₀_eq]
    simp only [map_neg, map_add, map_sub, map_mul, map_div₀, map_pow, map_natCast, map_ofNat, map_one,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [hB_eq]; field_simp [hcw]; ring
  have hshift_gauss :
      (∑ u : 𝓞 F ⧸ I₀, F_Q.q u * F_Q.b u (Ideal.Quotient.mk I₀ t₀)) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ)) =
      ∑ u : 𝓞 F ⧸ I₀, F_Q.q u := by
    have hqt0_ne : F_Q.q (Ideal.Quotient.mk I₀ t₀) ≠ 0 := fun h0 ↦ by
      have := F_Q.q_norm (Ideal.Quotient.mk I₀ t₀); rw [h0, norm_zero] at this; norm_num at this
    have hsum_eq : ∑ u : 𝓞 F ⧸ I₀, F_Q.q u * F_Q.b u (Ideal.Quotient.mk I₀ t₀) =
        (F_Q.q (Ideal.Quotient.mk I₀ t₀))⁻¹ * ∑ u : 𝓞 F ⧸ I₀, F_Q.q u := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (Ideal.Quotient.mk I₀ t₀)) _ _ fun u ↦ ?_
      change F_Q.q u * (F_Q.q (u + Ideal.Quotient.mk I₀ t₀) /
          (F_Q.q u * F_Q.q (Ideal.Quotient.mk I₀ t₀))) =
        (F_Q.q (Ideal.Quotient.mk I₀ t₀))⁻¹ * F_Q.q (u + Ideal.Quotient.mk I₀ t₀)
      have hqu_ne : F_Q.q u ≠ 0 := fun h0 ↦ by
        have := F_Q.q_norm u; rw [h0, norm_zero] at this; norm_num at this
      field_simp [hqu_ne, hqt0_ne]
    rw [hsum_eq, mul_right_comm, hconst_cancel, one_mul]
  have hinner_x (x : 𝓞 F) :
      (∑ q : 𝓞 F ⧸ I₀, postTerm (Quotient.out q) x) =
      rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x * ∑ u : 𝓞 F ⧸ I₀, F_Q.q u := by
    rw [(Fintype.sum_equiv (Equiv.addRight (Ideal.Quotient.mk I₀ (dInt * x)))
      (fun u ↦ postTerm (Quotient.out (u + Ideal.Quotient.mk I₀ (dInt * x))) x)
      (fun q ↦ postTerm (Quotient.out q) x) (fun _ ↦ rfl)).symm]
    have hcong (u : 𝓞 F ⧸ I₀) :
        postTerm (Quotient.out (u + Ideal.Quotient.mk I₀ (dInt * x))) x =
        rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x *
          (F_Q.q u * F_Q.b u (Ideal.Quotient.mk I₀ t₀) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              ((n : ℝ) * realEmb w e : ℂ) * (realEmb w a : ℂ) ^ 2 * (realEmb w ((A + D - 2) / C) : ℂ))) := by
      have hrel : Quotient.out (u + Ideal.Quotient.mk I₀ (dInt * x)) - (Quotient.out u + dInt * x) ∈ I₀ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, sub_self]
      have hwd := postTerm_wellDef_mod_I0 he hn hr hc' hA hD hB hC ha hb τ _ _ x hrel
      change postTerm _ x = postTerm _ x at hwd
      rw [hwd, hterm_factor x (Quotient.out u), Ideal.Quotient.mk_out]
    simp_rw [hcong, ← Finset.mul_sum, ← Finset.sum_mul, hshift_gauss]
  simp_rw [hinner_x]
  rw [(summable_rmThetaTerm he.2.1 hn τ a (fun w ↦ (realEmb w b : ℂ))).tsum_mul_right]
  change pre * (rmThetaAb e n a b τ * ∑ u, F_Q.q u) = (pre * ∑ u, F_Q.q u) * rmThetaAb e n a b τ
  ring

end GaussCollapse

end Lib.HilbertModularForms.Geometry.Engine.GAGA
