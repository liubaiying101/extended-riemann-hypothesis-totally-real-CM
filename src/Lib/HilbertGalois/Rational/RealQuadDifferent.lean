module

public import Lib.ClassField.Places.ProfiniteGalois
public import Lib.HilbertGalois.Rational.RealQuadIntegers
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Inverse different `𝔡⁻¹ = (√d)⁻¹` and reduction modulo `𝔭_d = (√d)`

* `realQuadModD`: canonical ring hom `𝓞 K_d →+* ZMod d` sending `u + B ω ↦ u + B · 2⁻¹`.
* `realQuadModD_eq_zero_iff`: `realQuadModD x = 0 ↔ realQuadSqrtInt d ∣ x`.
* `realQuadModD_conj`, `realQuadModD_norm`, `realQuadModD_trace`:
  `x' ≡ x`, `N(x) ≡ x²`, `Tr(x) ≡ 2 x (mod 𝔭_d)`.
* `realQuad_dual_one_eq`: `FractionalIdeal.dual ℤ ℚ 1 = spanSingleton (√d)⁻¹` (pinning DK's
  `periodIdeal P 1` to `𝔡⁻¹ = (1/√d) 𝓞 K_d`).
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma realQuad_half_sq {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    ((2 : ZMod d)⁻¹) ^ 2 = (2 : ZMod d)⁻¹ + ((((d : ℤ) - 1) / 4 : ℤ) : ZMod d) := by
  have : Fact d.Prime := ⟨hd⟩
  have hd2 : d ≠ 2 := by omega
  have h2 : (2 : ZMod d) ≠ 0 := by
    intro h
    have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h
    exact hd2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hd.ne_one)
  have hm : (4 : ZMod d) * ((((d : ℤ) - 1) / 4 : ℤ) : ZMod d) = (d : ZMod d) - 1 := by
    have : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1 := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod d) this
  rw [ZMod.natCast_self, zero_sub] at hm
  apply mul_left_cancel₀ (mul_ne_zero h2 h2)
  have hinv : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := mul_inv_cancel₀ h2
  calc
    (2 * 2) * ((2 : ZMod d)⁻¹) ^ 2 = (2 * (2 : ZMod d)⁻¹) ^ 2 := by ring
    _ = 1 := by rw [hinv, one_pow]
    _ = 2 * (2 * (2 : ZMod d)⁻¹) + (-1) := by rw [hinv]; ring
    _ = (2 * 2) * ((2 : ZMod d)⁻¹ + ((((d : ℤ) - 1) / 4 : ℤ) : ZMod d)) := by
        rw [← hm]; ring

/-- Reduction homomorphism `𝓞 (realQuadField d) →+* ZMod d` with kernel `(√d)`. -/
def realQuadModD {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    𝓞 (realQuadField d) →+* ZMod d :=
  let uOf (x : 𝓞 (realQuadField d)) := (exists_unique_int_omega hd hd8 x).choose.1
  let BOf (x : 𝓞 (realQuadField d)) := (exists_unique_int_omega hd hd8 x).choose.2
  let hspec (x : 𝓞 (realQuadField d)) :
      x = (uOf x : 𝓞 (realQuadField d)) + (BOf x : 𝓞 (realQuadField d)) * realQuadOmega d hd8 :=
    (exists_unique_int_omega hd hd8 x).choose_spec.1
  let huniq {u₁ B₁ u₂ B₂ : ℤ}
      (h : (u₁ : 𝓞 (realQuadField d)) + B₁ * realQuadOmega d hd8 =
        u₂ + B₂ * realQuadOmega d hd8) : u₁ = u₂ ∧ B₁ = B₂ := by
    have h1 := (exists_unique_int_omega hd hd8 ((u₁ : _) + B₁ * realQuadOmega d hd8)).choose_spec.2
    have heq : (u₁, B₁) = (u₂, B₂) := (h1 (u₁, B₁) rfl).trans (h1 (u₂, B₂) h).symm
    exact Prod.mk.inj heq
  { toFun := fun x ↦ (uOf x : ZMod d) + (BOf x : ZMod d) * (2 : ZMod d)⁻¹
    map_one' := by
      obtain ⟨hu, hB⟩ := huniq (by rw [← hspec 1]; simp :
        (uOf 1 : 𝓞 (realQuadField d)) + BOf 1 * _ = (1 : ℤ) + (0 : ℤ) * _)
      simp [hu, hB]
    map_zero' := by
      obtain ⟨hu, hB⟩ := huniq (by rw [← hspec 0]; simp :
        (uOf 0 : 𝓞 (realQuadField d)) + BOf 0 * _ = (0 : ℤ) + (0 : ℤ) * _)
      simp [hu, hB]
    map_add' := fun x y ↦ by
      obtain ⟨hu, hB⟩ := huniq (by
        rw [← hspec (x + y)]; nth_rw 1 [hspec x, hspec y]; push_cast; ring :
        (uOf (x + y) : 𝓞 (realQuadField d)) + BOf (x + y) * _ =
          ((uOf x + uOf y : ℤ) : _) + ((BOf x + BOf y : ℤ) : _) * _)
      simp only [hu, hB, Int.cast_add]; ring
    map_mul' := fun x y ↦ by
      obtain ⟨hu, hB⟩ := huniq (by
        rw [← hspec (x * y)]; nth_rw 1 [hspec x, hspec y]; push_cast
        linear_combination (BOf x : 𝓞 (realQuadField d)) * (BOf y : 𝓞 (realQuadField d)) *
          realQuadOmega_sq hd8 :
        (uOf (x * y) : 𝓞 (realQuadField d)) + BOf (x * y) * _ =
          ((uOf x * uOf y + BOf x * BOf y * (((d : ℤ) - 1) / 4) : ℤ) : _) +
          ((uOf x * BOf y + BOf x * uOf y + BOf x * BOf y : ℤ) : _) * _)
      simp only [hu, hB, Int.cast_add, Int.cast_mul]
      linear_combination -(BOf x * BOf y : ZMod d) * realQuad_half_sq hd hd8 }

private lemma two_ne_zero_zmod {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    (2 : ZMod d) ≠ 0 := by
  intro h
  have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h
  have hd2 : d ≠ 2 := by omega
  exact hd2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hd.ne_one)

private lemma realQuadModD_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    realQuadModD hd hd8 (realQuadOmega d hd8) = (2 : ZMod d)⁻¹ := by
  unfold realQuadModD
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h01 : ((0 : ℤ), (1 : ℤ)) = (exists_unique_int_omega hd hd8 (realQuadOmega d hd8)).choose :=
    (exists_unique_int_omega hd hd8 (realQuadOmega d hd8)).choose_spec.2 (0, 1) (by simp)
  rw [← h01]
  simp

private lemma realQuadSqrtInt_eq_omega {d : ℕ} (hd8 : d % 8 = 1) :
    realQuadSqrtInt d = (-1 : ℤ) + (2 : ℤ) * realQuadOmega d hd8 := by
  apply Subtype.ext
  push_cast
  change realQuadSqrtMem d = (-1 : realQuadField d) + 2 * ((1 + realQuadSqrtMem d) / 2)
  ring

/-- Kernel of `realQuadModD` is precisely the principal ideal `(√d)`. -/
theorem realQuadModD_eq_zero_iff {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    realQuadModD hd hd8 x = 0 ↔ realQuadSqrtInt d ∣ x := by
  have : Fact d.Prime := ⟨hd⟩
  have h20 : (2 : ZMod d) ≠ 0 := two_ne_zero_zmod hd hd8
  have hinv : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := mul_inv_cancel₀ h20
  constructor
  · intro hx
    obtain ⟨⟨u, B⟩, hxu, -⟩ := exists_unique_int_omega hd hd8 x
    dsimp only at hxu
    have hx' : (u : ZMod d) + (B : ZMod d) * (2 : ZMod d)⁻¹ = 0 := by
      simpa [hxu, map_add, map_mul, map_intCast, realQuadModD_omega] using hx
    have h2z : ((2 * u + B : ℤ) : ZMod d) = 0 := by
      calc
        ((2 * u + B : ℤ) : ZMod d) = 2 * (u : ZMod d) + (B : ZMod d) * (2 * (2 : ZMod d)⁻¹) := by
          push_cast; rw [hinv, mul_one]
        _ = 2 * ((u : ZMod d) + (B : ZMod d) * (2 : ZMod d)⁻¹) := by ring
        _ = 0 := by rw [hx', mul_zero]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u + B) d).mp h2z
    let m : ℤ := ((d : ℤ) - 1) / 4
    have hm : 4 * m = (d : ℤ) - 1 := by omega
    refine ⟨((2 * m * k - u : ℤ) : 𝓞 (realQuadField d)) +
      (k : 𝓞 (realQuadField d)) * realQuadOmega d hd8, ?_⟩
    rw [hxu]
    apply Subtype.ext
    change (u : realQuadField d) + (B : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) =
      realQuadSqrtMem d * (((2 * m * k - u : ℤ) : realQuadField d) +
        (k : realQuadField d) * ((1 + realQuadSqrtMem d) / 2))
    apply mul_left_cancel₀ (show (2 : realQuadField d) ≠ 0 by norm_num)
    have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
    have hkK : (2 : realQuadField d) * (u : realQuadField d) + (B : realQuadField d) =
        (d : realQuadField d) * (k : realQuadField d) := by exact_mod_cast hk
    have hmK : (4 : realQuadField d) * (m : realQuadField d) = (d : realQuadField d) - 1 := by
      exact_mod_cast hm
    push_cast
    linear_combination (1 + realQuadSqrtMem d) * hkK -
      (k : realQuadField d) * realQuadSqrtMem d * hmK - (k : realQuadField d) * hsq
  · rintro ⟨y, rfl⟩
    have hsqrt : realQuadModD hd hd8 (realQuadSqrtInt d) = 0 := by
      rw [realQuadSqrtInt_eq_omega hd8, map_add, map_mul, map_intCast, map_intCast,
        realQuadModD_omega]
      linear_combination hinv
    rw [map_mul, hsqrt, zero_mul]

/-- Reduction mod `𝔭_d` identifies conjugates, squares norms, and doubles traces. -/
theorem realQuadModD_conj_norm_trace {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    realQuadModD hd hd8 (realQuadConj d x) = realQuadModD hd hd8 x ∧
      (realQuadNorm d x : ZMod d) = (realQuadModD hd hd8 x) ^ 2 ∧
      (realQuadTrace d x : ZMod d) = 2 * realQuadModD hd hd8 x := by
  have : Fact d.Prime := ⟨hd⟩
  have h20 : (2 : ZMod d) ≠ 0 := two_ne_zero_zmod hd hd8
  have hinv : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := mul_inv_cancel₀ h20
  obtain ⟨⟨u, B⟩, hxu, -⟩ := exists_unique_int_omega hd hd8 x
  dsimp only at hxu
  have hmod : realQuadModD hd hd8 x = (u : ZMod d) + (B : ZMod d) * (2 : ZMod d)⁻¹ := by
    rw [hxu, map_add, map_mul, map_intCast, map_intCast, realQuadModD_omega]
  have hnt : realQuadNorm d x = u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 ∧
      realQuadTrace d x = 2 * u + B := by
    rw [hxu]
    exact realQuadNorm_trace_omega hd hd8 u B
  refine ⟨?_, ?_, ?_⟩
  · have hconj : realQuadConj d x = (u : 𝓞 (realQuadField d)) +
        (B : 𝓞 (realQuadField d)) * (1 - realQuadOmega d hd8) := by
      rw [hxu, map_add, map_mul, map_intCast, map_intCast, realQuadConj_omega hd hd8]
    rw [hconj, map_add, map_mul, map_intCast, map_intCast, map_sub, map_one,
      realQuadModD_omega, hmod]
    linear_combination -(B : ZMod d) * hinv
  · have hm : (4 : ZMod d) * ((((d : ℤ) - 1) / 4 : ℤ) : ZMod d) = -1 := by
      have : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1 := by omega
      have hcast : (4 : ZMod d) * ((((d : ℤ) - 1) / 4 : ℤ) : ZMod d) = (d : ZMod d) - 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → ZMod d) this
      simpa [ZMod.natCast_self] using hcast
    have hsq_half : ((2 : ZMod d)⁻¹) ^ 2 = -((((d : ℤ) - 1) / 4 : ℤ) : ZMod d) := by
      apply mul_left_cancel₀ (mul_ne_zero h20 h20)
      calc
        (2 * 2) * ((2 : ZMod d)⁻¹) ^ 2 = (2 * (2 : ZMod d)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hinv, one_pow]
        _ = (2 * 2) * (-((((d : ℤ) - 1) / 4 : ℤ) : ZMod d)) := by
          linear_combination hm
    rw [hnt.1, hmod]
    push_cast
    linear_combination -(u * B : ZMod d) * hinv - (B ^ 2 : ZMod d) * hsq_half
  · rw [hnt.2, hmod]
    push_cast
    linear_combination -(B : ZMod d) * hinv

private lemma exists_rat_add_rat_mul_sqrt {d : ℕ} (hd : d.Prime) (x : realQuadField d) :
    ∃ a b : ℚ, x = (a : realQuadField d) + (b : realQuadField d) * realQuadSqrtMem d := by
  have hint : IsIntegral ℚ (realQuadSqrt d) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
      simp [realQuadSqrt_sq]⟩
  let pb : PowerBasis ℚ (realQuadField d) := IntermediateField.adjoin.powerBasis hint
  obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval x
  have hf_lt : f.natDegree < 2 := by
    rwa [← pb.finrank, finrank_realQuadField_of_prime hd] at hf_deg
  let a : ℚ := f.coeff 0
  let b : ℚ := f.coeff 1
  have hf_eq : f = Polynomial.C a + Polynomial.C b * Polynomial.X := by
    ext n
    rcases n with _ | _ | n <;>
      [simp [a]; simp [b];
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]]
  refine ⟨a, b, ?_⟩
  rw [hf, hf_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
  rfl

private lemma trace_realQuadSqrtMem {d : ℕ} (hd : d.Prime) :
    Algebra.trace ℚ (realQuadField d) (realQuadSqrtMem d) = 0 := by
  have htr : Algebra.trace ℚ (realQuadField d) (quadGalAut d (realQuadSqrtMem d)) =
      Algebra.trace ℚ (realQuadField d) (realQuadSqrtMem d) :=
    Algebra.trace_eq_of_algEquiv (quadGalAut d) (realQuadSqrtMem d)
  rw [quadGalAut_sqrt hd, map_neg] at htr
  linarith

private lemma trace_ratCast_realQuadField {d : ℕ} (hd : d.Prime) (a : ℚ) :
    Algebra.trace ℚ (realQuadField d) (a : realQuadField d) = 2 * a := by
  have h : (a : realQuadField d) = algebraMap ℚ (realQuadField d) a := rfl
  rw [h, Algebra.trace_algebraMap, finrank_realQuadField_of_prime hd]
  norm_num

private lemma trace_ratCast_mul_sqrt {d : ℕ} (hd : d.Prime) (b : ℚ) :
    Algebra.trace ℚ (realQuadField d) ((b : realQuadField d) * realQuadSqrtMem d) = 0 := by
  have h : (b : realQuadField d) * realQuadSqrtMem d = b • realQuadSqrtMem d := by
    rw [Algebra.smul_def, eq_ratCast]
  rw [h, LinearMap.map_smul, trace_realQuadSqrtMem hd, smul_zero]

/-- The inverse different `FractionalIdeal.dual ℤ ℚ 1` of `K_d = ℚ(√d)` (`d ≡ 1 mod 8` prime) is
precisely the principal fractional ideal `(√d)⁻¹ 𝓞 K_d`. -/
theorem realQuad_dual_one_eq {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ := by
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  have hsqrt_ne : realQuadSqrtMem d ≠ 0 := by
    intro h0
    have hd0 : (d : realQuadField d) = (0 : ℕ) := by
      simpa using (by rw [← hsq, h0, zero_pow two_ne_zero] : (d : realQuadField d) = 0)
    exact hd.ne_zero (Nat.cast_injective hd0)
  ext x
  rw [FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_spanSingleton]
  constructor
  · intro hx
    obtain ⟨a, b, hx_eq⟩ := exists_rat_add_rat_mul_sqrt hd x
    have htr1 := hx 1 (FractionalIdeal.one_mem_one _)
    rw [Algebra.traceForm_apply, mul_one] at htr1
    obtain ⟨B, hB⟩ := htr1
    have htr_x : Algebra.trace ℚ (realQuadField d) x = 2 * a := by
      rw [hx_eq, map_add, trace_ratCast_mul_sqrt hd b, add_zero, trace_ratCast_realQuadField hd a]
    have h2a : 2 * a = B := by rw [← htr_x, ← hB]; rfl
    have htrω := hx (realQuadOmega d hd8 : realQuadField d)
      ((FractionalIdeal.mem_one_iff _).mpr ⟨realQuadOmega d hd8, rfl⟩)
    rw [Algebra.traceForm_apply] at htrω
    obtain ⟨k, hk⟩ := htrω
    have hω_eq : (realQuadOmega d hd8 : realQuadField d) = (1 + realQuadSqrtMem d) / 2 := rfl
    have hxω : x * (realQuadOmega d hd8 : realQuadField d) =
        (((a + b * d) / 2 : ℚ) : realQuadField d) +
          (((a + b) / 2 : ℚ) : realQuadField d) * realQuadSqrtMem d := by
      rw [hx_eq, hω_eq]
      push_cast
      linear_combination ((b : realQuadField d) / 2) * hsq
    have htr_xω : Algebra.trace ℚ (realQuadField d) (x * (realQuadOmega d hd8 : realQuadField d)) =
        a + b * d := by
      rw [hxω, map_add, trace_ratCast_mul_sqrt hd, add_zero, trace_ratCast_realQuadField hd]
      ring
    have hak : a + b * d = k := by rw [← htr_xω, ← hk]; rfl
    refine ⟨((k - B : ℤ) : 𝓞 (realQuadField d)) +
      (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8, ?_⟩
    rw [Algebra.smul_def]
    apply mul_right_cancel₀ hsqrt_ne
    rw [mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one]
    change (((k - B : ℤ) : realQuadField d) +
      (B : realQuadField d) * ((1 + realQuadSqrtMem d) / 2)) = x * realQuadSqrtMem d
    rw [hx_eq]
    have h2aK : (2 : realQuadField d) * (a : realQuadField d) = (B : realQuadField d) := by
      exact_mod_cast h2a
    have hakK : (a : realQuadField d) + (b : realQuadField d) * (d : realQuadField d) =
        (k : realQuadField d) := by
      exact_mod_cast hak
    push_cast
    linear_combination -hakK + ((1 - realQuadSqrtMem d) / 2) * h2aK -
      (b : realQuadField d) * hsq
  · rintro ⟨r, rfl⟩ y hy
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hy
    obtain ⟨⟨u, B⟩, hrs, -⟩ := exists_unique_int_omega hd hd8 (r * s)
    dsimp only at hrs
    have hmul : (r • (realQuadSqrtMem d)⁻¹) * (s : realQuadField d) =
        ((((2 * u + B : ℤ) : ℚ) / (2 * (d : ℚ)) : ℚ) : realQuadField d) * realQuadSqrtMem d +
          (((B : ℚ) / 2 : ℚ) : realQuadField d) := by
      rw [Algebra.smul_def]
      have hrsK : (r : realQuadField d) * (s : realQuadField d) =
          (u : realQuadField d) + (B : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) :=
        congrArg (Subtype.val : 𝓞 (realQuadField d) → realQuadField d) hrs
      apply mul_right_cancel₀ hsqrt_ne
      calc
        ((r : realQuadField d) * (realQuadSqrtMem d)⁻¹ * (s : realQuadField d)) *
              realQuadSqrtMem d
            = (r : realQuadField d) * (s : realQuadField d) *
                ((realQuadSqrtMem d)⁻¹ * realQuadSqrtMem d) := by ring
        _ = (r : realQuadField d) * (s : realQuadField d) := by
          rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
        _ = (u : realQuadField d) + (B : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) := hrsK
        _ = (((((2 * u + B : ℤ) : ℚ) / (2 * (d : ℚ)) : ℚ) : realQuadField d) *
                realQuadSqrtMem d +
              (((B : ℚ) / 2 : ℚ) : realQuadField d)) * realQuadSqrtMem d := by
          push_cast
          have hdK : (d : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
          field_simp [hdK]
          linear_combination -((2 * (u : realQuadField d) + (B : realQuadField d)) * hsq)
    rw [Algebra.traceForm_apply, hmul, map_add, trace_ratCast_mul_sqrt hd, zero_add,
      trace_ratCast_realQuadField hd]
    refine ⟨B, ?_⟩
    simp only [eq_intCast]
    ring

end Lib.HilbertGalois.Rational
