module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaQuadForm
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Coset Ideals `J₀`, `J` and Additive Character Orthogonality

Defines the fractional ideals `cosetJ0` (`J₀ = (C / (n e)) · 𝔡⁻¹`) and `cosetJ` (`J = N · J₀`),
proves their inclusions and dual lattice formula, and proves `coset_add_char_orthog` on
`I₀ ⧸ I.submoduleOf I₀`.
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section CosetIdeals

/-- Unit fractional ideal `J₀ = (C / (n e)) · 𝔡⁻¹`. -/
def cosetJ0 (e C : F) (n : ℕ) (he : e ≠ 0) (hn : n ≠ 0) (hC : C ≠ 0) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (C / ((n : F) * e)) * FractionalIdeal.dual ℤ ℚ 1)
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (div_ne_zero hC (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))

/-- Unit fractional ideal `J = N · J₀` (`N = 2 r n polDegree P e`). -/
def cosetJ (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e C : F) (n r : ℕ)
    (he : e ≠ 0) (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) (hC : C ≠ 0) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let N : ℕ := 2 * r * n * polDegree P e
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (N : F) * (cosetJ0 e C n he hn hC :
      FractionalIdeal (𝓞 F)⁰ F))
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hN))
      (cosetJ0 e C n he hn hC).ne_zero)

theorem cosetJ0_le_eight_r_sq {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e C : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hC : C ≠ 0)
    (hCmem : C ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) :
    (cosetJ0 e C n (ne_zero_of_isTotallyPositive he.2.1) hn hC : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r) : ℕ) : F) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hJ0_eq : (cosetJ0 e C n he0 hn hC : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (((n : F) * e)⁻¹) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ C * FractionalIdeal.dual ℤ ℚ 1) := by
    rw [cosetJ0, Units.val_mk0, div_eq_inv_mul, map_mul]; ring
  have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ C * FractionalIdeal.dual ℤ ℚ 1 ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hC_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ C ≤
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
          ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹) :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hCmem
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ C * FractionalIdeal.dual ℤ ℚ 1
        ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
            ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) *
            FractionalIdeal.dual ℤ ℚ 1 := by gcongr
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
            ((P : FractionalIdeal (𝓞 F)⁰ F) *
              ((FractionalIdeal.dual ℤ ℚ 1)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one]
  calc (cosetJ0 e C n he0 hn hC : FractionalIdeal (𝓞 F)⁰ F)
      = FractionalIdeal.spanSingleton (𝓞 F)⁰ (((n : F) * e)⁻¹) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ C * FractionalIdeal.dual ℤ ℚ 1) := hJ0_eq
    _ ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (((n : F) * e)⁻¹) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
            (P : FractionalIdeal (𝓞 F)⁰ F)) := by gcongr
    _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r) : ℕ) : F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) *
            (P : FractionalIdeal (𝓞 F)⁰ F)) := by
        simp only [← mul_assoc, ← map_mul]
        congr 2; push_cast; field_simp [he0, hn0]
    _ ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r) : ℕ) : F) * 1 := by
        gcongr; exact polDegree_mul_inv_e_P_le P he
    _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r) : ℕ) : F) := mul_one _

theorem cosetJ0_le_one {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e C : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hC : C ≠ 0)
    (hCmem : C ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) :
    (cosetJ0 e C n (ne_zero_of_isTotallyPositive he.2.1) hn hC : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  refine (cosetJ0_le_eight_r_sq he hn hC hCmem).trans ?_
  exact FractionalIdeal.spanSingleton_le_iff_mem.mpr
    ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((8 * (r * r) : ℕ) : 𝓞 F), by norm_cast⟩)

omit [NumberField.IsTotallyReal F] in
theorem cosetJ_le_cosetJ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e C : F} {n r : ℕ}
    (he : e ≠ 0) (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) (hC : C ≠ 0) :
    (cosetJ P e C n r he hn hr hd hC : FractionalIdeal (𝓞 F)⁰ F) ≤
      (cosetJ0 e C n he hn hC : FractionalIdeal (𝓞 F)⁰ F) := by
  simp only [cosetJ, Units.val_mk0]
  calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n * polDegree P e : ℕ) : F) *
        (cosetJ0 e C n he hn hC : FractionalIdeal (𝓞 F)⁰ F)
      ≤ 1 * (cosetJ0 e C n he hn hC : FractionalIdeal (𝓞 F)⁰ F) := by
        gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
            ⟨((2 * r * n * polDegree P e : ℕ) : 𝓞 F), by norm_cast⟩)
    _ = _ := one_mul _

omit [NumberField.IsTotallyReal F] in
theorem dual_cosetJ_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e C : F} {n r : ℕ}
    (he : e ≠ 0) (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) (hC : C ≠ 0) :
    FractionalIdeal.dual ℤ ℚ
        (cosetJ P e C n r he hn hr hd hC : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((n : F) * e / (((2 * r * n * polDegree P e : ℕ) : F) * C)) := by
  let N : ℕ := 2 * r * n * polDegree P e
  have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd)
  have hJ : (cosetJ P e C n r he hn hr hd hC : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * (C / ((n : F) * e))) *
        FractionalIdeal.dual ℤ ℚ 1 := by
    simp only [cosetJ, cosetJ0, Units.val_mk0, ← mul_assoc, ← map_mul]; rfl
  rw [hJ, dual_spanSingleton_mul_dual_one]
  congr 1; dsimp only [N]; field_simp [hN, he, hn, hC]

/-- Additive character orthogonality on `I₀ ⧸ I.submoduleOf I₀` where `I₀` and `I` are the
comap ideals of `cosetJ0` and `cosetJ`. -/
theorem coset_add_char_orthog {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e C : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hC : C ≠ 0)
    (hCmem : C ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
    {u : F}
    (hu : u ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (((2 * r * n * polDegree P e : ℕ) : F)⁻¹)) :
    let he0 := ne_zero_of_isTotallyPositive he.2.1
    let N : ℕ := 2 * r * n * polDegree P e
    let I₀ : Ideal (𝓞 F) := ((cosetJ0 e C n he0 hn hC : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
    let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)} * I₀
    (∑' y : I₀ ⧸ I.submoduleOf I₀,
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * u) : ℂ))) =
      if u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) then ((N ^ Module.finrank ℚ F : ℕ) : ℂ) else 0 := by
  intro he0 N I₀ I
  have hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hn) hd0
  have hI₀_coe : (I₀ : FractionalIdeal (𝓞 F)⁰ F) =
      (cosetJ0 e C n he0 hn hC : FractionalIdeal (𝓞 F)⁰ F) :=
    coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn hC hCmem)
  have hI₀0 : I₀ ≠ 0 := fun h ↦ (cosetJ0 e C n he0 hn hC).ne_zero (by rw [← hI₀_coe, h]; simp)
  have hfin : Finite (I₀ ⧸ I.submoduleOf I₀) := (card_subIdealQuot hI₀0 hN0).1
  let _ : Fintype (I₀ ⧸ I.submoduleOf I₀) := Fintype.ofFinite _
  have hcard : Nat.card (I₀ ⧸ I.submoduleOf I₀) = N ^ Module.finrank ℚ F :=
    (card_subIdealQuot hI₀0 hN0).2
  let φ : (I₀ ⧸ I.submoduleOf I₀) → ℂ := fun y ↦
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w (((n : F) * e / C) * (((Quotient.out y : I₀) : 𝓞 F) : F) * u) : ℂ))
  have hmul_dual {y : 𝓞 F} (hy : y ∈ I) :
      ((n : F) * e / C) * (y : F) * u ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hyJ : (y : F) ∈ (cosetJ P e C n r he0 hn hr hd0 hC : FractionalIdeal (𝓞 F)⁰ F) := by
      have hI_coe : (I : FractionalIdeal (𝓞 F)⁰ F) =
          (cosetJ P e C n r he0 hn hr hd0 hC : FractionalIdeal (𝓞 F)⁰ F) := by
        simp only [I, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
          hI₀_coe, cosetJ, Units.val_mk0, map_natCast]
        dsimp only [N]
      rw [← hI_coe]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hy, rfl⟩
    have hmem_dualJ : ((n : F) * e / ((N : F) * C)) * ((N : F) * u) ∈
        FractionalIdeal.dual ℤ ℚ (cosetJ P e C n r he0 hn hr hd0 hC : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [dual_cosetJ_eq P he0 hn hr hd0 hC, FractionalIdeal.mem_spanSingleton]
      rw [FractionalIdeal.mem_spanSingleton] at hu
      obtain ⟨w, hw⟩ := hu
      refine ⟨w, ?_⟩
      have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      calc w • (((n : F) * e) / ((N : F) * C))
          = (w : F) * (((n : F) * e) / ((N : F) * C)) := Algebra.smul_def _ _
        _ = (((n : F) * e) / ((N : F) * C)) * ((N : F) * ((N : F)⁻¹ * (w : F))) := by
            field_simp [hNF]
        _ = (((n : F) * e) / ((N : F) * C)) * ((N : F) * u) := by
            rw [← hw, Algebra.smul_def, mul_comm ((w : 𝓞 F) : F) _]
    refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mpr fun x hx ↦ ?_
    obtain ⟨x₀, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
    have hyx : (x₀ : F) * (y : F) ∈ (cosetJ P e C n r he0 hn hr hd0 hC : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [Algebra.smul_def] using
        ((cosetJ P e C n r he0 hn hr hd0 hC : FractionalIdeal (𝓞 F)⁰ F) :
          Submodule (𝓞 F) F).smul_mem x₀ hyJ
    have htr' := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
      (cosetJ P e C n r he0 hn hr hd0 hC).ne_zero).mp hmem_dualJ ((x₀ : F) * (y : F)) hyx
    have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have heq : ((n : F) * e / C * (y : F) * u) * (x₀ : F) =
        ((n : F) * e / ((N : F) * C) * ((N : F) * u)) * ((x₀ : F) * (y : F)) := by
      field_simp [hNF]
    simpa [heq] using htr'
  have hexp_one {t : F} (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w t : ℂ)) = 1 := by
    obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1
      (FractionalIdeal.one_mem_one _)
    have htr : ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (m : ℂ) := by
      rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, show t = t * 1 from (mul_one t).symm,
        ← Algebra.traceForm_apply, ← hm]; simp
    rw [htr, show 2 * Real.pi * Complex.I * (m : ℂ) = m * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hφ_mk (z : I₀) : φ (Submodule.Quotient.mk z) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * ((z : 𝓞 F) : F) * u) : ℂ)) := by
    have hdiff : ((Submodule.Quotient.mk z : I₀ ⧸ I.submoduleOf I₀).out : 𝓞 F) - (z : 𝓞 F) ∈ I := by
      have hm : (Submodule.Quotient.mk z : I₀ ⧸ I.submoduleOf I₀).out - z ∈ I.submoduleOf I₀ := by
        rw [← Submodule.Quotient.eq]; simp
      exact hm
    have heq : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((n : F) * e / C) * (((Submodule.Quotient.mk z : I₀ ⧸ I.submoduleOf I₀).out : 𝓞 F) : F) * u) : ℂ) =
        2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * ((z : 𝓞 F) : F) * u) : ℂ) +
        2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((n : F) * e / C) * (((((Submodule.Quotient.mk z : I₀ ⧸ I.submoduleOf I₀).out : 𝓞 F) - (z : 𝓞 F) : 𝓞 F) : F)) * u) : ℂ) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (2 * Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
      simp only [map_sub, map_mul, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    change Complex.exp _ = Complex.exp _
    rw [heq, Complex.exp_add, hexp_one (hmul_dual hdiff), mul_one]
  have hφ0 : φ 0 = 1 := by
    rw [← Submodule.Quotient.mk_zero (p := I.submoduleOf I₀), hφ_mk]; simp
  have hφ_add (y₁ y₂ : I₀ ⧸ I.submoduleOf I₀) : φ (y₁ + y₂) = φ y₁ * φ y₂ := by
    obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y₁
    obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y₂
    rw [← Submodule.Quotient.mk_add, hφ_mk, hφ_mk, hφ_mk, ← Complex.exp_add]
    congr 1; rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (2 * Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    simp only [Submodule.coe_add, map_add, map_mul,
      Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hs := addChar_sum_eq φ hφ0 hφ_add
  change ∑ y : I₀ ⧸ I.submoduleOf I₀, φ y = _ at hs
  rw [tsum_fintype, hs, Fintype.card_eq_nat_card, hcard]
  have hall : (∀ y : I₀ ⧸ I.submoduleOf I₀, φ y = 1) ↔ u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    constructor
    · intro h
      rw [← FractionalIdeal.dual_dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)]
      refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)).mpr fun δ hδ ↦ ?_
      have hyJ : (C / ((n : F) * e)) * δ ∈ (I₀ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hI₀_coe, cosetJ0, Units.val_mk0]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hδ
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hyJ
      have h1 := h (Submodule.Quotient.mk ⟨y₀, hy₀⟩)
      rw [hφ_mk] at h1
      have hval : ((n : F) * e / C) * ((y₀ : 𝓞 F) : F) * u = u * δ := by
        change ((n : F) * e / C) * (algebraMap (𝓞 F) F y₀) * u = u * δ
        rw [hy₀_eq]; field_simp [he0, hn, hC]
      rw [hval, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have htr : ∑ w : InfinitePlace F, realEmb w (u * δ) = (k : ℝ) := by
        have htrC : (2 * Real.pi * Complex.I) * (∑ w : InfinitePlace F, (realEmb w (u * δ) : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hk
        have hnz : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have := mul_left_cancel₀ hnz htrC
        exact_mod_cast this
      have htrQ : ((Algebra.traceForm ℚ F u δ : ℚ) : ℝ) = (k : ℝ) := by
        rw [Algebra.traceForm_apply, ← sum_realEmb_eq_trace, htr]
      have htrQ' : Algebra.traceForm ℚ F u δ = (k : ℚ) := by exact_mod_cast htrQ
      exact ⟨k, by simp [htrQ']⟩
    · intro hu1 y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hφ_mk]
      have hzJ : ((z : 𝓞 F) : F) ∈ (cosetJ0 e C n he0 hn hC : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← hI₀_coe]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨z.1, z.2, rfl⟩
      have hmul : ((n : F) * e / C) * ((z : 𝓞 F) : F) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simp only [cosetJ0, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hzJ
        obtain ⟨δ, hδ, hδ_eq⟩ := hzJ
        have : ((n : F) * e / C) * ((z : 𝓞 F) : F) = δ := by
          rw [hδ_eq]; field_simp [he0, hn, hC]
        rwa [this]
      have hmul_u : ((n : F) * e / C) * ((z : 𝓞 F) : F) * u ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [mul_one] using FractionalIdeal.mul_mem_mul hmul hu1
      exact hexp_one hmul_u
  simp_rw [hall]

end CosetIdeals

end Lib.HilbertModularForms.Geometry.Engine