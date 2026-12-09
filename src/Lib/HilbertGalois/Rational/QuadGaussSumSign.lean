module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGaussSum
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# Quadratic Gauss sum sign `+√d` and level-`f'` Gauss sum factorization

* `quadGaussSum_eq_sqrt`: `∑_{s < d} (s / d) e(s / d) = +√d` for prime `d ≡ 1 (mod 8)`
  (via `TauCeti.quadraticExpSum_one_eq_gaussSum` and `TauCeti.sum_range_cexp_two_pi_I_sq_div`).
* `quadExpSum_prime_eq`, `quadExpSum_prime_pow_succ_succ`, `quadExpSum_d_pow`:
  1D quadratic exponential sum modulo odd prime powers `p^j` and `d^j`.
* `kernelLevelGaussSum_eq_mul_char`: `G_{f'}(n) = G_{f'}(1) · χ_ψ(n)`.
* `kernelGaussSum_one_eq_level_mul_sqrt`: `G_tot(1) = conj(χ_ψ(d)) · (f' / d) · G_{f'}(1) · √d`.
* `kernelFourierConst_ne_zero`: `C₀ ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private lemma sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (f : ℕ → ℂ) :
    ∑ x : ZMod M, f x.val = ∑ x ∈ Finset.range M, f x :=
  Finset.sum_bij (fun (x : ZMod M) _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun x₁ _ x₂ _ h ↦ by rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, h])
    (fun m hm ↦ ⟨(m : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩) (fun _ _ ↦ rfl)

private lemma sum_range_mul_eq (A B : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (A * B), f x = ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f (b * A + a) := by
  rcases eq_or_ne A 0 with rfl | hA; · simp
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.2 * A + p.1) (fun _ hp ↦ ?_) (fun p hp q hq h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith
  · simp only [Finset.mem_product, Finset.mem_range] at hp hq
    exact Prod.ext (by simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using congrArg (· % A) h)
      (by simpa [Nat.add_div_of_dvd_right (dvd_mul_left A _), Nat.div_eq_of_lt hp.1, Nat.div_eq_of_lt hq.1,
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hA)] using congrArg (· / A) h)
  · exact ⟨(x % A, x / A), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (Nat.pos_of_ne_zero hA)),
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith [Finset.mem_range.mp hx]))⟩, Nat.div_add_mod' x A⟩

private lemma cexp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) : Complex.exp (x + k * (2 * Real.pi * Complex.I)) = Complex.exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdAddChar_zmod_ne_one (M : ℕ) [NeZero M] [Fact (1 < M)] : (ZMod.stdAddChar (N := M)) ≠ 1 :=
  fun h ↦ one_ne_zero (ZMod.injective_stdAddChar (by rw [DFunLike.congr_fun h 1, one_apply, AddChar.map_zero_eq_one]))

private lemma sum_range_sq_div_eq_sqrt {d : ℕ} (hd8 : d % 8 = 1) :
    ∑ r ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) ^ 2 / (d : ℂ))) = (Real.sqrt d : ℂ) := by
  have hI : (-Complex.I) ^ d = -Complex.I := by
    rw [show d = 4 * (d / 4) + 1 by omega, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; rw [Complex.I_pow_four], one_pow, one_mul, pow_one]
  rw [show ∑ r ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) ^ 2 / (d : ℂ))) =
      ∑ r ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / (d : ℂ)) from Finset.sum_congr rfl fun _ _ ↦ by ring_nf,
    TauCeti.sum_range_cexp_two_pi_I_sq_div d, show (1 + Complex.I) / 2 * (1 + (-Complex.I) ^ d) = 1 by rw [hI]; ring_nf; rw [Complex.I_sq]; norm_num, one_mul]

private lemma quadraticExpSum_stdAddChar_eq (p : ℕ) [NeZero p] (a : ℤ) :
    TauCeti.quadraticExpSum (ZMod.stdAddChar (N := p)) (a : ZMod p) =
      ∑ x ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (((a * (x : ℤ) ^ 2 : ℤ) : ℂ) / (p : ℂ))) := by
  rw [TauCeti.quadraticExpSum_def, ← sum_zmod_eq_sum_range p]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (a : ZMod p) * x ^ 2 = ((a * (x.val : ℤ) ^ 2 : ℤ) : ZMod p) by push_cast; simp, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma exp_zmod_periodic (M : ℕ) [NeZero M] (n : ℕ) {s₁ s₂ : ℤ} (h : (M : ℤ) ∣ s₁ - s₂) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s₁ : ℂ) / (M : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s₂ : ℂ) / (M : ℂ))) := by
  obtain ⟨k, hk⟩ := h; have hs₁ : s₁ = s₂ + k * M := (by linarith); have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * (s₁ : ℂ) / (M : ℂ)) = 2 * Real.pi * Complex.I * ((n : ℂ) * (s₂ : ℂ) / (M : ℂ)) +
    ((n : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) by rw [hs₁]; push_cast; field_simp, cexp_add_int_mul_two_pi_I]

private lemma sum_zmod_mul_crt {A B : ℕ} [NeZero A] [NeZero B] (hAB : Nat.Coprime A B) (g : ZMod (A * B) → ℂ) :
    ∑ s : ZMod (A * B), g s = ∑ x : ZMod A, ∑ y : ZMod B, g ((x.val * B + y.val * A : ℕ) : ZMod (A * B)) := by
  have : NeZero (A * B) := ⟨mul_ne_zero (NeZero.ne A) (NeZero.ne B)⟩
  have hbij : Function.Bijective (fun p : ZMod A × ZMod B ↦ ((p.1.val * B + p.2.val * A : ℕ) : ZMod (A * B))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq ↦ ?_, by simp⟩
    have hA : p.1 * (B : ZMod A) = q.1 * (B : ZMod A) := by
      simpa [map_add, map_mul, ZMod.natCast_zmod_val, ZMod.natCast_self] using congrArg (ZMod.castHom (dvd_mul_right A B) (ZMod A)) hpq
    have hB : p.2 * (A : ZMod B) = q.2 * (A : ZMod B) := by
      simpa [map_add, map_mul, ZMod.natCast_zmod_val, ZMod.natCast_self] using congrArg (ZMod.castHom (dvd_mul_left B A) (ZMod B)) hpq
    exact Prod.ext ((ZMod.isUnit_iff_coprime B A).mpr hAB.symm |>.mul_right_cancel hA) ((ZMod.isUnit_iff_coprime A B).mpr hAB |>.mul_right_cancel hB)
  rw [← Fintype.sum_prod_type']; exact (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).symm

private lemma zmod_crt_dvd_sub {A B : ℕ} [NeZero A] [NeZero B] (x : ZMod A) (y : ZMod B) :
    ((A * B : ℕ) : ℤ) ∣ ((((x.val * B + y.val * A : ℕ) : ZMod (A * B)).val : ℤ) - ((x.val : ℤ) * B + (y.val : ℤ) * A)) := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; simp

private lemma stdAddChar_nat_mul_eq_exp (M n : ℕ) [NeZero M] (u : ZMod M) :
    ZMod.stdAddChar ((n : ZMod M) * u) = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / (M : ℂ))) := by
  rw [show (n : ZMod M) * u = (((n * u.val : ℕ) : ℤ) : ZMod M) by simp, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma exp_crt_split (A B : ℕ) [NeZero A] [NeZero B] (n : ℕ) (x : ZMod A) (y : ZMod B) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((x.val * B + y.val * A : ℕ) : ℂ) / ((A * B : ℕ) : ℂ))) =
      ZMod.stdAddChar ((n : ZMod A) * x) * ZMod.stdAddChar ((n : ZMod B) * y) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A); have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * ((x.val * B + y.val * A : ℕ) : ℂ) / ((A * B : ℕ) : ℂ)) =
    2 * Real.pi * Complex.I * ((n : ℂ) * (x.val : ℂ) / (A : ℂ)) + 2 * Real.pi * Complex.I * ((n : ℂ) * (y.val : ℂ) / (B : ℂ)) by
      push_cast; field_simp, Complex.exp_add, stdAddChar_nat_mul_eq_exp, stdAddChar_nat_mul_eq_exp]

private lemma star_dirichlet_eq_inv {M : ℕ} [NeZero M] (η : DirichletCharacter ℂ M) (a : ZMod M) : starRingEnd ℂ (η a) = η⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm : ‖η a‖ = 1 := by
      rw [← ha.unit_spec]
      have hk : (η (ha.unit : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hk, norm_one])
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj hnorm]
  · rw [MulChar.map_nonunit η ha, map_zero, MulChar.map_nonunit η⁻¹ ha]

/-- Gauss's sign evaluation: `∑_{s < d} (s / d) exp(2πi s / d) = +√d` for prime `d ≡ 1 (mod 8)`. -/
theorem quadGaussSum_eq_sqrt {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) :
    ∑ s ∈ Finset.range d, (legendreSym d (s : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) / (d : ℂ))) = (Real.sqrt d : ℂ) := by
  have hd_prime : d.Prime := Fact.out; have : NeZero d := ⟨hd_prime.ne_zero⟩; have : Fact (1 < d) := ⟨hd_prime.one_lt⟩
  have hq := TauCeti.quadraticExpSum_one_eq_gaussSum (R := ℂ) (by rw [ZMod.ringChar_zmod_n]; omega) (stdAddChar_zmod_ne_one d)
  have hL : TauCeti.quadraticExpSum (ZMod.stdAddChar (N := d)) 1 = (Real.sqrt d : ℂ) := by
    have h1 := quadraticExpSum_stdAddChar_eq d 1
    simp only [Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast] at h1; exact h1.trans (sum_range_sq_div_eq_sqrt hd8)
  have hR : gaussSum ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) (ZMod.stdAddChar (N := d)) =
      ∑ s ∈ Finset.range d, (legendreSym d (s : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) / (d : ℂ))) := by
    rw [gaussSum, ← sum_zmod_eq_sum_range d]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [MulChar.ringHomComp_apply, eq_intCast]
    have hexp : ZMod.stdAddChar s = Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) / (d : ℂ))) := by
      rw [show ZMod.stdAddChar s = ZMod.stdAddChar ((s.val : ℤ) : ZMod d) by simp, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [show (quadraticChar (ZMod d) s : ℂ) = (legendreSym d (s.val : ℤ) : ℂ) by simp [legendreSym], hexp]
  rw [← hR, ← hq, hL]

/-- Twisting the 1D quadratic exponential sum mod an odd prime `p` by `a` (`p ∤ a`). -/
theorem quadExpSum_prime_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∑ x ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (((a * (x : ℤ) ^ 2 : ℤ) : ℂ) / (p : ℂ))) =
      (legendreSym p a : ℂ) * ∑ r ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) ^ 2 / (p : ℂ))) := by
  let _ := hp2; have hp_prime : p.Prime := Fact.out; have : NeZero p := ⟨hp_prime.ne_zero⟩; have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have h := TauCeti.quadraticExpSum_eq_quadraticChar_mul (R := ℂ) (stdAddChar_zmod_ne_one p)
    (fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
  rw [quadraticExpSum_stdAddChar_eq p a, show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, quadraticExpSum_stdAddChar_eq p 1] at h
  simpa [legendreSym] using h

/-- Two-step reduction `G₁(p^{j+2}, a) = p · G₁(p^j, a)` for an odd prime `p` and `p ∤ a`. -/
theorem quadExpSum_prime_pow_succ_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∑ x ∈ Finset.range (p ^ (j + 2)),
      Complex.exp (2 * Real.pi * Complex.I * (((a * (x : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) =
      (p : ℂ) * ∑ x ∈ Finset.range (p ^ j),
        Complex.exp (2 * Real.pi * Complex.I * (((a * (x : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ j : ℕ) : ℂ))) := by
  have hp_prime : p.Prime := Fact.out; have : NeZero p := ⟨hp_prime.ne_zero⟩; have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [show Finset.range (p ^ (j + 2)) = Finset.range (p ^ (j + 1) * p) by rw [show p ^ (j + 2) = p ^ (j + 1) * p by ring], sum_range_mul_eq]
  have hinner (r : ℕ) : ∑ q ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I *
        (((a * ((q * p ^ (j + 1) + r : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) =
      (if p ∣ r then (p : ℂ) else 0) * Complex.exp (2 * Real.pi * Complex.I * (((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) := by
    have hsplit (q : ℕ) : Complex.exp (2 * Real.pi * Complex.I *
          (((a * ((q * p ^ (j + 1) + r : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) *
          ZMod.stdAddChar (((2 * a * (r : ℤ) : ℤ) : ZMod p) * (q : ZMod p)) := by
      rw [show ((2 * a * (r : ℤ) : ℤ) : ZMod p) * (q : ZMod p) = (((2 * a * (r : ℤ) * (q : ℤ) : ℤ)) : ZMod p) by push_cast; ring,
        ZMod.stdAddChar_coe, ← Complex.exp_add]
      rw [show 2 * Real.pi * Complex.I * (((a * ((q * p ^ (j + 1) + r : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ)) =
        (2 * Real.pi * Complex.I * (((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ)) +
          2 * Real.pi * Complex.I * ((2 * a * (r : ℤ) * (q : ℤ) : ℤ) : ℂ) / (p : ℂ)) +
        ((a * (q : ℤ) ^ 2 * (p : ℤ) ^ j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; have hPj : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j hp_c
          rw [show (p : ℂ) ^ (j + 1) = (p : ℂ) ^ j * (p : ℂ) by rw [pow_succ],
            show (p : ℂ) ^ (j + 2) = (p : ℂ) ^ j * (p : ℂ) * (p : ℂ) by rw [pow_succ, pow_succ]]
          generalize (p : ℂ) ^ j = P at hPj ⊢; field_simp; ring, cexp_add_int_mul_two_pi_I]
    simp_rw [hsplit, ← Finset.mul_sum]; rw [mul_comm]; congr 1
    rw [← sum_zmod_eq_sum_range p (fun q ↦ ZMod.stdAddChar (((2 * a * (r : ℤ) : ℤ) : ZMod p) * (q : ZMod p))),
      show ∑ x : ZMod p, ZMod.stdAddChar (((2 * a * (r : ℤ) : ℤ) : ZMod p) * (x.val : ZMod p)) =
        ∑ x : ZMod p, ZMod.stdAddChar.mulShift ((2 * a * (r : ℤ) : ℤ) : ZMod p) x from
        Finset.sum_congr rfl fun x _ ↦ by rw [ZMod.natCast_zmod_val, AddChar.mulShift_apply]]
    by_cases hpr : p ∣ r
    · have hz : ((2 * a * (r : ℤ) : ℤ) : ZMod p) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpr) _
      simp [hpr, hz]
    · have hz : ((2 * a * (r : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hdvd
        rcases (Nat.prime_iff_prime_int.mp hp_prime).dvd_mul.mp hdvd with h2a | hr
        · rcases (Nat.prime_iff_prime_int.mp hp_prime).dvd_mul.mp h2a with h2 | ha'
          · exact hp2 (by have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h2); have := hp_prime.two_le; omega)
          · exact ha ha'
        · exact hpr (Int.ofNat_dvd.mp hr)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]; exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hz)
  rw [Finset.sum_congr rfl fun r _ ↦ hinner r,
    show Finset.range (p ^ (j + 1)) = Finset.range (p * p ^ j) by rw [show p ^ (j + 1) = p * p ^ j by ring],
    sum_range_mul_eq p (p ^ j), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hk_only : ∑ k ∈ Finset.range p, (if p ∣ y * p + k then (p : ℂ) else 0) *
        Complex.exp (2 * Real.pi * Complex.I * (((a * ((y * p + k : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) =
      ∑ k ∈ Finset.range p, if k = 0 then (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((a * ((y * p : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ))) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdvd : p ∣ y * p + k ↔ k = 0 := by
      rw [Nat.dvd_add_right (dvd_mul_left p y)]
      exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.mp hk), fun h ↦ h ▸ dvd_zero p⟩
    simp only [hdvd]; by_cases hk0 : k = 0 <;> simp [hk0]
  rw [hk_only, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hp_prime.pos) h]
  congr 2; push_cast; rw [show (p : ℂ) ^ (j + 2) = (p : ℂ) ^ j * (p : ℂ) ^ 2 by ring]; field_simp

/-- Exact 1D quadratic exponential sum modulo `d^j` for prime `d ≡ 1 (mod 8)` and `d ∤ a`. -/
theorem quadExpSum_d_pow {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (j : ℕ) {a : ℤ} (ha : ¬ (d : ℤ) ∣ a) :
    ∑ x ∈ Finset.range (d ^ j), Complex.exp (2 * Real.pi * Complex.I * (((a * (x : ℤ) ^ 2 : ℤ) : ℂ) / ((d ^ j : ℕ) : ℂ))) =
      (legendreSym d a : ℂ) ^ j * (d : ℂ) ^ (j / 2) * (if Odd j then (Real.sqrt d : ℂ) else 1) := by
  have hd2 : d ≠ 2 := by omega
  have hleg_sq : (legendreSym d a : ℂ) ^ 2 = 1 := by
    have h0 : (a : ZMod d) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a d).mp h)
    rcases (quadraticChar_isQuadratic (ZMod d)) (a : ZMod d) with h0' | h1 | hm1
    · exfalso; exact h0 ((quadraticChar_eq_zero_iff).mp h0')
    · simp [legendreSym, h1]
    · simp [legendreSym, hm1]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · simp
    · simpa [pow_one] using (quadExpSum_prime_eq hd2 ha).trans (by rw [sum_range_sq_div_eq_sqrt hd8])
    · rw [quadExpSum_prime_pow_succ_succ hd2 j ha, ih j (by omega), show (j + 2) / 2 = j / 2 + 1 by omega,
        show (if Odd (j + 2) then (Real.sqrt d : ℂ) else 1) = if Odd j then (Real.sqrt d : ℂ) else 1 by simp [Nat.odd_add],
        show j + 1 + 1 = j + 2 from rfl, pow_add, hleg_sq, pow_add (d : ℂ), pow_one]; ring

/-- Level-`f'` Gauss sum factorization `G_{f'}(n) = G_{f'}(1) · χ_ψ(n)` for all `n : ℕ`. -/
theorem kernelLevelGaussSum_eq_mul_char (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) :
    kernelLevelGaussSum 𝔫 ψ n = kernelLevelGaussSum 𝔫 ψ 1 * ratDirichletChar 𝔫 ψ (n : ZMod (Ideal.absNorm 𝔫.1)) := by
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f := χ.conductor
  set P₀ := kernelUnramRad 𝔫 ψ; set f' := kernelModulus 𝔫 ψ
  have : NeZero N := ⟨absNorm_ne_zero_of_mem 𝔫⟩; have : NeZero f := ⟨DirichletCharacter.conductor_ne_zero _⟩
  obtain ⟨hf'N, hf'_ne, _, hcop_f_P₀⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have : NeZero f' := ⟨hf'_ne⟩; have : NeZero P₀ := ⟨fun h0 ↦ hf'_ne (by change f * P₀ = 0; rw [h0, mul_zero])⟩
  have hf'_dvd_N : f' ∣ N := ⟨kernelCofactor 𝔫 ψ, hf'N.symm⟩
  by_cases hcop : Nat.Coprime n N
  · let u₀ : (ZMod N)ˣ := ZMod.unitOfCoprime n hcop; let u : ℤ := ((u₀⁻¹ : (ZMod N)ˣ).val.val : ℤ)
    have hu_cast : (u : ZMod N) = (u₀⁻¹ : (ZMod N)ˣ) := by simp [u]
    have hu_cop : IsCoprime u (N : ℤ) := Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u₀⁻¹)
    have hnu_N : (n : ZMod N) * (u : ZMod N) = 1 := by rw [hu_cast, show (n : ZMod N) = (u₀ : ZMod N) by simp [u₀], Units.mul_inv]
    have hnu_f' : (n : ZMod f') * (u : ZMod f') = 1 := by simpa [map_mul, map_one] using congrArg (ZMod.castHom hf'_dvd_N (ZMod f')) hnu_N
    have hu_unit_f' : IsUnit (u : ZMod f') := IsUnit.of_mul_eq_one (n : ZMod f') (by rw [mul_comm, hnu_f'])
    have hbij : Function.Bijective (fun s' : ZMod f' ↦ (u : ZMod f') * s') :=
      ⟨fun _ _ hab ↦ hu_unit_f'.mul_left_cancel hab,
       fun y ↦ ⟨(n : ZMod f') * y, by dsimp; rw [← mul_assoc, mul_comm (u : ZMod f') (n : ZMod f'), hnu_f', one_mul]⟩⟩
    unfold kernelLevelGaussSum; dsimp only
    rw [← sum_zmod_eq_sum_range f', ← sum_zmod_eq_sum_range f', (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).symm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    let s : ZMod f' := (u : ZMod f') * s'
    have hs_dvd : (f' : ℤ) ∣ (s.val : ℤ) - u * (s'.val : ℤ) := by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [s]
    have hstar : starRingEnd ℂ (χ (u : ZMod N)) = χ (n : ZMod N) := by
      rw [star_dirichlet_eq_inv χ (u : ZMod N), hu_cast, MulChar.inv_apply_eq_inv',
        (inv_eq_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one] : χ (u₀⁻¹ : (ZMod N)ˣ) * χ (u₀ : (ZMod N)ˣ) = 1)).symm,
        inv_inv]; simp [u₀]
    have hns_dvd : (f' : ℤ) ∣ (n : ℤ) * (s.val : ℤ) - (s'.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp [s]; rw [← mul_assoc, hnu_f', one_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s.val : ℂ) / (f' : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (s'.val : ℂ) / (f' : ℂ))) := by
      simpa only [Nat.cast_one, one_mul, Int.cast_mul, Int.cast_natCast] using exp_zmod_periodic f' 1 hns_dvd
    rw [show ((u : ZMod f') * s').val = s.val from rfl, kernelLevelWeight_congr_mul 𝔫 ψ hu_cop hs_dvd, hstar, hexp]; ring
  · have hχ0 : χ (n : ZMod N) = 0 := by exact_mod_cast (DirichletCharacter.apply_eq_zero_iff χ n).mpr (by rwa [Nat.isCoprime_iff_coprime])
    rw [hχ0, mul_zero]; obtain ⟨p, hp_prime, hp_gcd⟩ := Nat.exists_prime_and_dvd hcop
    have hpn : p ∣ n := hp_gcd.trans (Nat.gcd_dvd_left n N); have hpN : p ∣ N := hp_gcd.trans (Nat.gcd_dvd_right n N)
    set S := N.primeFactors.filter (fun q ↦ ¬ q ∣ f)
    by_cases hpf : p ∣ f
    · have hg0 : gaussSum χ.primitiveCharacter⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod f)) = 0 := by
        have hf0 : χ.primitiveCharacter (n : ZMod f) = 0 := by
          exact_mod_cast (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter n).mpr
            (by rw [Nat.isCoprime_iff_coprime]; exact fun hc ↦ hp_prime.not_dvd_one (hc ▸ Nat.dvd_gcd hpn hpf))
        rw [gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := f)) χ.primitiveCharacter_isPrimitive.inv (n : ZMod f), inv_inv, hf0, zero_mul]
      unfold kernelLevelGaussSum; dsimp only; rw [← sum_zmod_eq_sum_range f']
      rw [show (∑ s : ZMod f', kernelLevelWeight 𝔫 ψ (s.val : ℤ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s.val : ℂ) / (f' : ℂ)))) =
          ∑ s : ZMod (f * P₀), kernelLevelWeight 𝔫 ψ (s.val : ℤ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s.val : ℂ) / ((f * P₀ : ℕ) : ℂ))) from rfl,
        sum_zmod_mul_crt hcop_f_P₀]
      have hterm (a : ZMod f) (b : ZMod P₀) :
          kernelLevelWeight 𝔫 ψ ((((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀)).val : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀)).val : ℂ)) / ((f * P₀ : ℕ) : ℂ))) =
          (starRingEnd ℂ (χ.primitiveCharacter (P₀ : ZMod f)) * (χ.primitiveCharacter⁻¹ a * ZMod.stdAddChar.mulShift (n : ZMod f) a)) *
          ((∏ q ∈ S, if (q : ℤ) ∣ (b.val : ℤ) then ((q : ℂ) - 1) else -1) * ZMod.stdAddChar ((n : ZMod P₀) * b)) := by
        let u : ZMod (f * P₀) := ((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀)); let u₀ : ℤ := (a.val : ℤ) * P₀ + (b.val : ℤ) * f
        have hu_dvd : ((f * P₀ : ℕ) : ℤ) ∣ (u.val : ℤ) - u₀ := zmod_crt_dvd_sub a b
        have hu_mod : ((u.val : ℤ) : ZMod f) = (P₀ : ZMod f) * a := by
          rw [(ZMod.intCast_eq_intCast_iff_dvd_sub (u.val : ℤ) u₀ f).mpr (dvd_sub_comm.mp (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right f P₀)) hu_dvd))]
          push_cast [u₀]; rw [ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
        have hS_eq : (∏ q ∈ S, if (q : ℤ) ∣ (u.val : ℤ) then ((q : ℂ) - 1) else -1) = ∏ q ∈ S, if (q : ℤ) ∣ (b.val : ℤ) then ((q : ℂ) - 1) else -1 := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hq_P0 : (q : ℤ) ∣ (P₀ : ℤ) := Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem id hq)
          have hq_not_f : ¬ (q : ℤ) ∣ (f : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
          have hiff : ((q : ℤ) ∣ (u.val : ℤ)) ↔ ((q : ℤ) ∣ (b.val : ℤ)) := by
            rw [Int.dvd_iff_dvd_of_dvd_sub (dvd_trans (dvd_mul_of_dvd_right hq_P0 f) hu_dvd),
              show u₀ = (a.val : ℤ) * P₀ + (b.val : ℤ) * f from rfl, Int.dvd_add_right (dvd_mul_of_dvd_right hq_P0 _),
              (Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).dvd_mul]; simp only [hq_not_f, or_false]
          simp only [hiff]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / ((f * P₀ : ℕ) : ℂ))) =
            ZMod.stdAddChar.mulShift (n : ZMod f) a * ZMod.stdAddChar ((n : ZMod P₀) * b) := by
          rw [← Int.cast_natCast u.val, exp_zmod_periodic (f * P₀) n hu_dvd,
            show ((u₀ : ℤ) : ℂ) = ((a.val * P₀ + b.val * f : ℕ) : ℂ) by push_cast [u₀]; ring, exp_crt_split f P₀ n a b, AddChar.mulShift_apply]
        unfold kernelLevelWeight; dsimp only; rw [hu_mod, map_mul, map_mul, star_dirichlet_eq_inv χ.primitiveCharacter a, hS_eq, hexp]; ring
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b, ← Finset.sum_mul_sum, ← Finset.mul_sum]
      change (starRingEnd ℂ (χ.primitiveCharacter (P₀ : ZMod f)) * gaussSum χ.primitiveCharacter⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod f))) * _ = 0
      rw [hg0, mul_zero, zero_mul]
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpN, NeZero.ne N⟩, hpf⟩
      set P₁ := (S.erase p).prod id; set M := f * P₁
      have hP₀_eq : P₀ = P₁ * p := by change S.prod id = P₁ * p; rw [← Finset.mul_prod_erase S id hpS, mul_comm]; simp [P₁]
      have hf'_eq : kernelModulus 𝔫 ψ = M * p := by change f * P₀ = M * p; rw [hP₀_eq]; ring
      have hp_not_M : ¬ p ∣ M := fun hd ↦ (hp_prime.dvd_mul.mp hd).elim hpf (hp_prime.coprime_iff_not_dvd.mp
        (Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).mpr
          fun h ↦ Finset.ne_of_mem_erase hq h.symm))
      unfold kernelLevelGaussSum; dsimp only; rw [hf'_eq, sum_range_mul_eq M p]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hM_ne : (M : ℂ) ≠ 0 := fun h0 ↦ hf'_ne (by rw [hf'_eq, Nat.cast_eq_zero.mp h0, zero_mul])
      have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero; obtain ⟨n₀, hn₀⟩ := hpn
      have hinner (k : ℕ) : kernelLevelWeight 𝔫 ψ ((k * M + r : ℕ) : ℤ) *
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((k * M + r : ℕ) : ℂ) / ((M * p : ℕ) : ℂ))) =
          (if (p : ℤ) ∣ ((k * M + r : ℕ) : ℤ) then (p : ℂ) - 1 else -1) *
            (starRingEnd ℂ (χ.primitiveCharacter (r : ZMod f)) * (∏ q ∈ S.erase p, if (q : ℤ) ∣ (r : ℤ) then ((q : ℂ) - 1) else -1) *
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (r : ℂ) / ((M * p : ℕ) : ℂ)))) := by
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((k * M + r : ℕ) : ℂ) / ((M * p : ℕ) : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (r : ℂ) / ((M * p : ℕ) : ℂ))) := by
          rw [hn₀, show 2 * Real.pi * Complex.I * (((p * n₀ : ℕ) : ℂ) * ((k * M + r : ℕ) : ℂ) / ((M * p : ℕ) : ℂ)) =
            2 * Real.pi * Complex.I * (((p * n₀ : ℕ) : ℂ) * (r : ℂ) / ((M * p : ℕ) : ℂ)) +
            ((n₀ : ℤ) * (k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp; ring, cexp_add_int_mul_two_pi_I]
        have hchar : (((k * M + r : ℕ) : ℤ) : ZMod f) = (r : ZMod f) := by push_cast; simp [M, ZMod.natCast_self]
        have hprod_erase : (∏ q ∈ S, if (q : ℤ) ∣ ((k * M + r : ℕ) : ℤ) then ((q : ℂ) - 1) else -1) =
            (if (p : ℤ) ∣ ((k * M + r : ℕ) : ℤ) then (p : ℂ) - 1 else -1) * ∏ q ∈ S.erase p, if (q : ℤ) ∣ (r : ℤ) then ((q : ℂ) - 1) else -1 := by
          rw [← Finset.mul_prod_erase S _ hpS]; congr 1
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hq_P₁ : (q : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr ((Finset.dvd_prod_of_mem id hq).trans (dvd_mul_left P₁ f))
          simp [Int.dvd_add_right (dvd_mul_of_dvd_right hq_P₁ (k : ℤ))]
        unfold kernelLevelWeight; dsimp only; rw [hchar, hprod_erase, hexp]; push_cast; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.sum_mul]; have : NeZero p := ⟨hp_prime.ne_zero⟩
      let uM : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime M p).mpr (hp_prime.coprime_iff_not_dvd.mpr hp_not_M).symm).unit
      let k₀ : ℕ := (-(r : ZMod p) * (uM⁻¹ : (ZMod p)ˣ)).val; have hk₀_lt : k₀ < p := ZMod.val_lt _
      have hk_iff (k : ℕ) (hk : k < p) : (p : ℤ) ∣ ((k * M + r : ℕ) : ℤ) ↔ k = k₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [add_eq_zero_iff_eq_neg, show (M : ZMod p) = (uM : ZMod p) from rfl,
          show (k : ZMod p) * (uM : ZMod p) = -(r : ZMod p) ↔ (k : ZMod p) = (k₀ : ZMod p) by
            rw [← Units.mul_left_inj uM⁻¹, mul_assoc, Units.mul_inv, mul_one, ZMod.natCast_zmod_val]]
        exact ⟨fun h ↦ by simpa [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hk₀_lt] using congrArg ZMod.val h, fun h ↦ by subst h; rfl⟩
      rw [show ∑ k ∈ Finset.range p, (if (p : ℤ) ∣ ((k * M + r : ℕ) : ℤ) then (p : ℂ) - 1 else -1) =
          (∑ k ∈ Finset.range p, if k = k₀ then (p : ℂ) else 0) - ∑ _ ∈ Finset.range p, (1 : ℂ) from by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [hk_iff k (Finset.mem_range.mp hk)]; split_ifs <;> ring, Finset.sum_ite_eq']
      simp [hk₀_lt]

/-- Splitting `G_tot(1)` into `G_{f'}(1)` and `+√d` (using `quadGaussSum_eq_sqrt`). -/
theorem kernelGaussSum_one_eq_level_mul_sqrt {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelGaussSum d 𝔫 ψ 1 =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (d : ZMod (Ideal.absNorm 𝔫.1))) *
        (legendreSym d (kernelModulus 𝔫 ψ : ℤ) : ℂ) * kernelLevelGaussSum 𝔫 ψ 1 * (Real.sqrt d : ℂ) := by
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f' := kernelModulus 𝔫 ψ
  obtain ⟨hf'N, hf'_ne, _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; have hd_prime : d.Prime := Fact.out
  have : NeZero f' := ⟨hf'_ne⟩; have : NeZero d := ⟨hd_prime.ne_zero⟩; have : NeZero (f' * d) := ⟨mul_ne_zero hf'_ne hd_prime.ne_zero⟩
  have hcop_d_N : Nat.Coprime d N := hd_prime.coprime_iff_not_dvd.mpr hdN
  have hcop_f'_d : Nat.Coprime f' d := (hcop_d_N.coprime_dvd_right ⟨kernelCofactor 𝔫 ψ, hf'N.symm⟩).symm
  unfold kernelGaussSum; dsimp only; rw [← sum_zmod_eq_sum_range (f' * d), sum_zmod_mul_crt hcop_f'_d]
  have hterm (u : ZMod f') (c : ZMod d) :
      kernelLevelWeight 𝔫 ψ ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℤ)) *
        (legendreSym d ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℤ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℂ)) / ((f' * d : ℕ) : ℂ))) =
      ((starRingEnd ℂ (χ (d : ZMod N)) * (legendreSym d (f' : ℤ) : ℂ)) *
        (kernelLevelWeight 𝔫 ψ (u.val : ℤ) * Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (u.val : ℂ) / (f' : ℂ))))) *
        ((legendreSym d (c.val : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((c.val : ℂ) / (d : ℂ)))) := by
    let s : ZMod (f' * d) := ((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)); let s₀ : ℤ := (u.val : ℤ) * d + (c.val : ℤ) * f'
    have hs_dvd : ((f' * d : ℕ) : ℤ) ∣ (s.val : ℤ) - s₀ := zmod_crt_dvd_sub u c
    have hw : kernelLevelWeight 𝔫 ψ (s.val : ℤ) = starRingEnd ℂ (χ (d : ZMod N)) * kernelLevelWeight 𝔫 ψ (u.val : ℤ) := by
      have h1 : (f' : ℤ) ∣ (s.val : ℤ) - s₀ := dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right f' d)) hs_dvd
      have h2 : (f' : ℤ) ∣ s₀ - (d : ℤ) * (u.val : ℤ) := ⟨(c.val : ℤ), by dsimp [s₀]; ring⟩
      simpa using kernelLevelWeight_congr_mul 𝔫 ψ (Nat.isCoprime_iff_coprime.mpr hcop_d_N) (by simpa [sub_add_sub_cancel] using dvd_add h1 h2)
    have hleg : (legendreSym d (s.val : ℤ) : ℂ) = (legendreSym d (f' : ℤ) : ℂ) * (legendreSym d (c.val : ℤ) : ℂ) := by
      have hsd : (s.val : ZMod d) = (c.val * f' : ZMod d) := by
        simpa [s₀, ZMod.natCast_self] using (ZMod.intCast_eq_intCast_iff_dvd_sub (s.val : ℤ) s₀ d).mpr
          (dvd_sub_comm.mp (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left d f')) hs_dvd))
      have h1 : legendreSym d (s.val : ℤ) = legendreSym d ((c.val : ℤ) * (f' : ℤ)) := by simp only [legendreSym, Int.cast_natCast, Int.cast_mul]; congr 1
      rw [h1, legendreSym.mul, mul_comm (legendreSym d (c.val : ℤ))]; push_cast; rfl
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (s.val : ℂ) / ((f' * d : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (u.val : ℂ) / (f' : ℂ))) * Complex.exp (2 * Real.pi * Complex.I * ((c.val : ℂ) / (d : ℂ))) := by
      rw [← Int.cast_natCast s.val, exp_zmod_periodic (f' * d) 1 hs_dvd,
        show ((s₀ : ℤ) : ℂ) = ((u.val * d + c.val * f' : ℕ) : ℂ) by push_cast [s₀]; ring,
        exp_crt_split f' d 1 u c, stdAddChar_nat_mul_eq_exp, stdAddChar_nat_mul_eq_exp]; congr 2; ring
    rw [hw, hleg, hexp]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ hterm u c, ← Finset.sum_mul_sum, ← Finset.mul_sum,
    sum_zmod_eq_sum_range f' (fun k ↦ kernelLevelWeight 𝔫 ψ (k : ℤ) * Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (k : ℂ) / (f' : ℂ)))),
    sum_zmod_eq_sum_range d (fun k ↦ (legendreSym d (k : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ)))),
    quadGaussSum_eq_sqrt hd8]; unfold kernelLevelGaussSum; dsimp only

/-- Unconditional nonvanishing of the global Fourier constant `C₀ = kernelFourierConst d k 𝔫 ψ`. -/
theorem kernelFourierConst_ne_zero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelFourierConst d k 𝔫 ψ ≠ 0 := by
  unfold kernelFourierConst; obtain ⟨_, hf'_ne, _, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ; have hd_prime : d.Prime := Fact.out
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (mul_ne_zero hf'_ne hd_prime.ne_zero))))
    (div_ne_zero (pow_ne_zero k (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))) (kernelGaussSum_one_ne_zero hd8 𝔫 hdN ψ)

end Lib.HilbertGalois.Rational
