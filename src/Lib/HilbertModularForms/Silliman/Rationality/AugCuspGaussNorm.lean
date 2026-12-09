module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspDuality
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Norm-Squared Formula for `cuspGaussSum`

Proves `cuspGaussSum_mul_conj_eq` and `cuspGaussSum_ne_zero_iff`:
`G(δ₂) * conj G(δ₂) = |𝓞_F / I| · 2^[F:ℚ]` if `cuspLinChar δ₂ = cuspQuadChar`, and `0` otherwise.
-/

@[expose] public section

noncomputable section

open Complex Finset Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section GaussNormSq

private lemma finset_sum_char_eq {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ℂ) (hadd : ∀ x y, f (x + y) = f x * f y) :
    ∑ x : A, f x = if ∀ x, f x = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hshift : f a * ∑ x : A, f x = ∑ x : A, f x := by
      rw [Finset.mul_sum]
      calc ∑ x : A, f a * f x = ∑ x : A, f (a + x) := Finset.sum_congr rfl fun x _ ↦ (hadd a x).symm
        _ = ∑ x : A, f x := Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl
    have hmul : (f a - 1) * ∑ x : A, f x = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha)

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hval : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;>
    simp [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
      show (1 + 1 : ZMod 2) = 0 from rfl]

private lemma cuspCosetPhase_conj (e : F) (n : ℕ) (ac α β : F) (m : 𝓞 F) :
    starRingEnd ℂ (cuspCosetPhase e n ac α β m) =
      Complex.exp (-(Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + α) : ℂ) ^ 2 * (realEmb w ac : ℂ) +
            2 * (realEmb w ((m : F) + α) : ℂ) * (realEmb w β : ℂ)))) := by
  unfold cuspCosetPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_sum, map_add, map_pow, map_ofNat]
  ring

private lemma mem_cuspBaseIntIdeal_iff_forall_exp_eq_one {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (ac : F) (h : 𝓞 F) :
    h ∈ cuspBaseIntIdeal he hn ac ↔
      ∀ v : 𝓞 F,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (h : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v : F) : ℂ)) = 1 := by
  have hmem_iff : h ∈ cuspBaseIntIdeal he hn ac ↔
      (n : F) * e * (h : F) * ac ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    constructor
    · intro hh
      have h1 := cuspBaseUnit_mul_ac_le_dual he hn ac (FractionalIdeal.mem_singleton_mul.mpr ⟨(h : F), hh, rfl⟩)
      convert h1 using 1; ring
    · intro hh
      change (h : F) ∈ (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)
      have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * (h : F)) *
            (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) ≤
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        intro x hx
        rw [FractionalIdeal.mem_singleton_mul] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hy_sup : y ∈ ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F) ⊔
            ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) := hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy_sup
        rw [mul_add]
        refine FractionalIdeal.mem_coeToSubmodule.mp <|
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
        · have hy₁' : y₁ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mem_coeToSubmodule.mp hy₁
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy₁'
          obtain ⟨d₁, hd₁, hd₁_eq⟩ := hy₁'
          have hhd := FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h, rfl⟩) hd₁
          rw [one_mul] at hhd
          refine FractionalIdeal.mem_coeToSubmodule.mpr (by convert hhd using 1; rw [hd₁_eq]; field_simp [mul_ne_zero (Nat.cast_ne_zero.mpr hn) he])
        · have hy₂' : y₂ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ac * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [mul_one]; exact FractionalIdeal.mem_coeToSubmodule.mp hy₂
          obtain ⟨u, hu, hu_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hy₂'
          have hhu := FractionalIdeal.mul_mem_mul hu hh
          rw [one_mul] at hhu
          refine FractionalIdeal.mem_coeToSubmodule.mpr (by convert hhu using 1; rw [hu_eq]; ring)
      rw [cuspBaseUnit_val]
      have hmul := mul_le_mul_of_nonneg_left hle (FractionalIdeal.zero_le
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
          (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹))
      have hleft : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
            (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * (h : F)) *
              (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) := by
        rw [show FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e * (h : F)) =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) from map_mul _ _ _]
        calc _ = ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
              (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
              (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
                (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = _ := by rw [inv_mul_cancel₀ (mul_ne_zero hneI (cuspDualUnit he hn ac).ne_zero), one_mul]
      rw [hleft] at hmul
      exact hmul (FractionalIdeal.mem_spanSingleton_self _ _)
  rw [hmem_iff, FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]
  constructor
  · intro hdual v
    have htv : ((n : F) * e * (h : F) * ac) * (v : F) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]
      intro x hx
      have hvx : (v : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [one_mul] using FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨v, rfl⟩) hx
      simpa [Algebra.traceForm_apply, mul_assoc] using hdual ((v : F) * x) hvx
    have h1 := exp_pi_I_two_trace_eq_one' htv
    convert h1 using 2; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  · intro hexp x hx
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
    have hv := hexp v
    have harg : Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (h : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v : F) : ℂ) =
        (((Algebra.trace ℚ F (((n : F) * e * (h : F) * ac) * (v : F)) : ℚ) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      rw [← sum_realEmb_eq_trace, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    rw [harg, Complex.exp_eq_one_iff] at hv
    obtain ⟨m, hm⟩ := hv
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmc : (((Algebra.trace ℚ F (((n : F) * e * (h : F) * ac) * (v : F)) : ℚ) : ℝ) : ℂ) = (m : ℂ) :=
      mul_right_cancel₀ hpi hm
    have hmq : Algebra.trace ℚ F (((n : F) * e * (h : F) * ac) * (v : F)) = (m : ℚ) := by
      exact_mod_cast hmc
    exact ⟨m, by simpa [Algebra.traceForm_apply] using hmq.symm⟩

private lemma exp_innerChar_period_shift {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F)
    (h v₁ v₂ : 𝓞 F) (hz : v₁ - v₂ ∈ cuspPeriodIntIdeal he hn ac) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (h : F) : ℂ) *
          (realEmb w ac : ℂ) * (realEmb w (v₁ : F) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (h : F) : ℂ) *
          (realEmb w ac : ℂ) * (realEmb w (v₂ : F) : ℂ)) := by
  have hz' : ((v₁ - v₂ : 𝓞 F) : F) ∈ (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := hz
  rw [cuspPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
  obtain ⟨y, hy, hy_eq⟩ := hz'
  have hhy : (h : F) * ((n : F) * e * ac * y) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [one_mul] using FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h, rfl⟩)
      (cuspBaseUnit_mul_ac_le_dual he hn ac (FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩))
  have h1 := exp_pi_I_two_trace_eq_one' hhy
  symm
  rw [← mul_one (Complex.exp _), ← show (1 : ℂ) ^ 2 = 1 from one_pow 2, ← h1, sq,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hv1 : (v₁ : F) = (v₂ : F) + (2 : F) * y := by
    have : ((v₁ - v₂ : 𝓞 F) : F) = (2 : F) * y := hy_eq
    push_cast at this; linear_combination this
  rw [hv1]; simp only [map_add, map_mul, map_ofNat, map_natCast, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring

/-- **Norm-squared formula for `cuspGaussSum`:**
`G(δ₂) * conj G(δ₂) = |𝓞_F / I| · 2^[F:ℚ]` if `cuspLinChar δ₂ = cuspQuadChar`, and `0` otherwise. -/
theorem cuspGaussSum_mul_conj_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F) (δ₂ : RMTwoTorsionIndex P) :
    let he0 := ne_zero_of_isTotallyPositive he.2.1
    cuspGaussSum P he n r hn ac δ₂ * starRingEnd ℂ (cuspGaussSum P he n r hn ac δ₂) =
      if cuspLinChar P he n r hn ac δ₂ = cuspQuadChar he0 hn.pos.ne' ac then
        (Nat.card (𝓞 F ⧸ cuspPeriodIntIdeal he0 hn.pos.ne' ac) * 2 ^ Module.finrank ℚ F : ℂ)
      else 0 := by
  intro he0
  let I := cuspPeriodIntIdeal he0 hn.pos.ne' ac
  let J := cuspBaseIntIdeal he0 hn.pos.ne' ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspPeriodIntIdeal_ne_bot he0 hn.pos.ne' ac)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let α := (r : F) * rmTwoTorsionLift0 P δ₂
  let β := (r : F) * rmTwoTorsionLift1 P δ₂
  let Φ (u : 𝓞 F ⧸ I) : ℂ := cuspCosetPhase e n ac α β u.out
  have hΦ_mk (m : 𝓞 F) : Φ (Submodule.Quotient.mk m) = cuspCosetPhase e n ac α β m := by
    have hdiff : (Submodule.Quotient.mk m : 𝓞 F ⧸ I).out - m ∈ I :=
      (Submodule.Quotient.eq I).mp (Quotient.out_eq (Submodule.Quotient.mk m : 𝓞 F ⧸ I))
    have hsum : m + ((Submodule.Quotient.mk m : 𝓞 F ⧸ I).out - m) =
        (Submodule.Quotient.mk m : 𝓞 F ⧸ I).out := by ring
    dsimp only [Φ]; rw [← hsum]; exact cuspCosetPhase_add_period he hn ac δ₂ m hdiff
  have hprod : cuspGaussSum P he n r hn ac δ₂ * starRingEnd ℂ (cuspGaussSum P he n r hn ac δ₂) =
      ∑ h : 𝓞 F ⧸ I, ∑ v : 𝓞 F ⧸ I, Φ (v + h) * starRingEnd ℂ (Φ v) := by
    change (∑ u : 𝓞 F ⧸ I, Φ u) * starRingEnd ℂ (∑ v : 𝓞 F ⧸ I, Φ v) = _
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    calc ∑ v : 𝓞 F ⧸ I, ∑ u : 𝓞 F ⧸ I, Φ u * starRingEnd ℂ (Φ v)
        = ∑ v : 𝓞 F ⧸ I, ∑ h : 𝓞 F ⧸ I, Φ (v + h) * starRingEnd ℂ (Φ v) :=
          Finset.sum_congr rfl fun v _ ↦ Fintype.sum_equiv (Equiv.addLeft v).symm _ _ fun _ ↦ by simp
      _ = ∑ h : 𝓞 F ⧸ I, ∑ v : 𝓞 F ⧸ I, Φ (v + h) * starRingEnd ℂ (Φ v) := Finset.sum_comm
  let innerChar (h : 𝓞 F ⧸ I) (v : 𝓞 F ⧸ I) : ℂ :=
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      2 * ((n : ℝ) * realEmb w e : ℂ) * (realEmb w (h.out : F) : ℂ) *
        (realEmb w ac : ℂ) * (realEmb w (v.out : F) : ℂ))
  have hout (u : 𝓞 F ⧸ I) : Submodule.Quotient.mk u.out = u := Quotient.out_eq u
  have hsplit (h v : 𝓞 F ⧸ I) :
      Φ (v + h) * starRingEnd ℂ (Φ v) =
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w (h.out : F) : ℂ) ^ 2 * (realEmb w ac : ℂ) +
            2 * (realEmb w (h.out : F) : ℂ) * ((realEmb w α : ℂ) * (realEmb w ac : ℂ) + (realEmb w β : ℂ)))) *
        innerChar h v := by
    have hvh : Φ (v + h) = cuspCosetPhase e n ac α β (v.out + h.out) := by
      rw [← hΦ_mk (v.out + h.out), Submodule.Quotient.mk_add, hout, hout]
    rw [hvh]; dsimp only [Φ, innerChar]; rw [cuspCosetPhase_conj, cuspCosetPhase, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [← mul_neg, ← mul_add, ← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, Complex.ofReal_add]; ring
  have hinner_add (h : 𝓞 F ⧸ I) : ∀ v₁ v₂ : 𝓞 F ⧸ I,
      innerChar h (v₁ + v₂) = innerChar h v₁ * innerChar h v₂ := fun v₁ v₂ ↦ by
    have hz : (v₁ + v₂).out - (v₁.out + v₂.out) ∈ I :=
      (Submodule.Quotient.eq I).mp (by rw [hout, Submodule.Quotient.mk_add, hout, hout])
    dsimp only [innerChar]
    rw [exp_innerChar_period_shift he0 hn.pos.ne' ac h.out (v₁ + v₂).out (v₁.out + v₂.out) hz,
      ← Complex.exp_add]
    congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [map_add, Complex.ofReal_add]; ring
  have hinner_sum (h : 𝓞 F ⧸ I) :
      ∑ v : 𝓞 F ⧸ I, innerChar h v =
        if h.out ∈ J then (Fintype.card (𝓞 F ⧸ I) : ℂ) else 0 := by
    rw [finset_sum_char_eq (innerChar h) (hinner_add h)]
    congr 1; rw [propext_iff, mem_cuspBaseIntIdeal_iff_forall_exp_eq_one he0 hn.pos.ne' ac h.out]
    refine ⟨fun hall v ↦ ?_, fun hall v ↦ hall v.out⟩
    have hv : innerChar h (Submodule.Quotient.mk v) = 1 := hall (Submodule.Quotient.mk v)
    dsimp only [innerChar] at hv
    have hz : (Submodule.Quotient.mk v : 𝓞 F ⧸ I).out - v ∈ I :=
      (Submodule.Quotient.eq I).mp (hout (Submodule.Quotient.mk v : 𝓞 F ⧸ I))
    rwa [exp_innerChar_period_shift he0 hn.pos.ne' ac h.out _ v hz] at hv
  let K := CuspBaseQuot he0 hn.pos.ne' ac
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [card_cuspBaseQuot_eq]; positivity)
  let _ : Fintype K := Fintype.ofFinite K
  let ιK : K ↪ 𝓞 F ⧸ I :=
    ⟨QuotientAddGroup.lift (I.submoduleOf J).toAddSubgroup
        (I.mkQ.comp J.subtype).toAddMonoidHom (fun x hx ↦ (Submodule.Quotient.mk_eq_zero I).mpr hx),
      by
        intro a b hab
        induction a using Submodule.Quotient.induction_on with | _ x =>
        induction b using Submodule.Quotient.induction_on with | _ y =>
        exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.eq I).mp hab)⟩
  have hrange : ∀ h : 𝓞 F ⧸ I, h.out ∈ J ↔ ∃ k : K, ιK k = h := fun h ↦ by
    refine ⟨fun hh ↦ ⟨Submodule.Quotient.mk ⟨h.out, hh⟩, hout h⟩, ?_⟩
    rintro ⟨k, rfl⟩
    induction k using Submodule.Quotient.induction_on with | _ x =>
    have hdiff : (Submodule.Quotient.mk x.1 : 𝓞 F ⧸ I).out - x.1 ∈ I :=
      (Submodule.Quotient.eq I).mp (hout _)
    have hIJ : I ≤ J := by dsimp only [I, J]; rw [cuspPeriodIntIdeal_eq_two_mul]; exact Ideal.mul_le_right
    have := J.add_mem x.2 (hIJ hdiff)
    change (Submodule.Quotient.mk x.1 : 𝓞 F ⧸ I).out ∈ J
    simpa using this
  rw [hprod]
  have houter : (∑ h : 𝓞 F ⧸ I, ∑ v : 𝓞 F ⧸ I, Φ (v + h) * starRingEnd ℂ (Φ v)) =
      (Fintype.card (𝓞 F ⧸ I) : ℂ) * ∑ k : K,
        (-1 : ℂ) ^ (cuspQuadChar he0 hn.pos.ne' ac k + cuspLinChar P he n r hn ac δ₂ k).val := by
    simp_rw [hsplit, ← Finset.mul_sum, hinner_sum, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ ↦ ιK k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrange (ιK k)).mpr ⟨k, rfl⟩⟩)
      (fun k₁ _ k₂ _ h ↦ ιK.injective h)
      (fun h hh ↦ by obtain ⟨k, rfl⟩ := (hrange h).mp (Finset.mem_filter.mp hh).2; exact ⟨k, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ ?_)
    induction k using Submodule.Quotient.induction_on with | _ x =>
    have hι : (ιK (Submodule.Quotient.mk x)).out ∈ J := (hrange _).mpr ⟨_, rfl⟩
    let hJ : J := ⟨(ιK (Submodule.Quotient.mk x)).out, hι⟩
    have hmk_eq : (Submodule.Quotient.mk hJ : K) = Submodule.Quotient.mk x :=
      ιK.injective (hout _)
    conv_lhs => rw [← hmk_eq]
    rw [neg_one_pow_zmod2_add, cuspLinChar_apply_mk]
    have hq_val : cuspQuadChar he0 hn.pos.ne' ac (Submodule.Quotient.mk hJ) =
        (dualIntTrace (cusp_quad_mem_dual he0 hn.pos.ne' ac hJ) : ZMod 2) := rfl
    rw [hq_val, ← exp_pi_I_dual_eq_neg_one_pow (cusp_quad_mem_dual he0 hn.pos.ne' ac hJ),
      ← exp_pi_I_dual_eq_neg_one_pow (cusp_lin_mem_dual (r := r) he hn.pos.ne' ac δ₂ hJ),
      ← Complex.exp_add, mul_comm (Fintype.card (𝓞 F ⧸ I) : ℂ)]
    congr 1; congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hJ, α, β, map_add, map_mul, map_pow, map_ofNat, map_natCast, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring
  rw [houter, finset_sum_char_eq (fun k : K ↦ (-1 : ℂ) ^ (cuspQuadChar he0 hn.pos.ne' ac k +
      cuspLinChar P he n r hn ac δ₂ k).val)
    (fun k₁ k₂ ↦ by rw [map_add, map_add, add_add_add_comm, neg_one_pow_zmod2_add])]
  have hval : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hiff : (∀ k : K, (-1 : ℂ) ^ (cuspQuadChar he0 hn.pos.ne' ac k +
        cuspLinChar P he n r hn ac δ₂ k).val = 1) ↔
      cuspLinChar P he n r hn ac δ₂ = cuspQuadChar he0 hn.pos.ne' ac := by
    refine ⟨fun hall ↦ ?_, fun heq k ↦ by
      rw [heq]; generalize cuspQuadChar he0 hn.pos.ne' ac k = a
      rcases hval a with rfl | rfl <;>
        simp [show (0 : ZMod 2).val = 0 from rfl, show (1 + 1 : ZMod 2) = 0 from rfl]⟩
    ext k; have hk := hall k
    generalize cuspQuadChar he0 hn.pos.ne' ac k = a at hk ⊢
    generalize cuspLinChar P he n r hn ac δ₂ k = b at hk ⊢
    rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;>
      simp [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] at hk ⊢ <;>
      norm_num at hk
  rw [show (if ∀ k : K, (-1 : ℂ) ^ (cuspQuadChar he0 hn.pos.ne' ac k +
        cuspLinChar P he n r hn ac δ₂ k).val = 1 then (Fintype.card K : ℂ) else 0) =
      if cuspLinChar P he n r hn ac δ₂ = cuspQuadChar he0 hn.pos.ne' ac then (Fintype.card K : ℂ) else 0 by
    simp only [hiff]]
  split_ifs
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_cuspBaseQuot_eq]; push_cast; rfl
  · simp

lemma cuspGaussSum_ne_zero_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F) (δ₂ : RMTwoTorsionIndex P) :
    cuspGaussSum P he n r hn ac δ₂ ≠ 0 ↔
      cuspLinChar P he n r hn ac δ₂ = cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have h := cuspGaussSum_mul_conj_eq P he (r := r) hn ac δ₂
  dsimp only at h
  have hI_pos : 0 < Nat.card (𝓞 F ⧸ cuspPeriodIntIdeal he0 hn.pos.ne' ac) := by
    have : Finite (𝓞 F ⧸ cuspPeriodIntIdeal he0 hn.pos.ne' ac) :=
      finite_idealQuot (cuspPeriodIntIdeal_ne_bot he0 hn.pos.ne' ac)
    exact Nat.card_pos
  constructor
  · intro hne; by_contra hne_ch
    simp only [hne_ch, ↓reduceIte] at h
    exact hne ((mul_eq_zero.mp h).resolve_right (by simpa [map_eq_zero]))
  · intro heq h0
    simp only [heq, ↓reduceIte, h0, zero_mul] at h
    have hpos : (Nat.card (𝓞 F ⧸ cuspPeriodIntIdeal he0 hn.pos.ne' ac) * 2 ^ Module.finrank ℚ F : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero hI_pos.ne' (pow_ne_zero _ two_ne_zero)
    exact hpos h.symm

end GaussNormSq

end Lib.HilbertModularForms.Silliman.Rationality
