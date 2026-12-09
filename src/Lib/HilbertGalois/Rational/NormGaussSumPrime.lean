module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# Quadratic norm Gauss sum: CRT, powers of `2`, and odd primes `p ≠ d`

* `normGaussSum_mul_coprime`: CRT multiplicativity
  `normGaussSum d (A * B) s = normGaussSum d A (s * B) * normGaussSum d B (s * A)`.
* `normGaussSum_two_pow`: for `d ≡ 1 (mod 8)` and odd `s`, `normGaussSum d (2^j) s = 2^j`
  (Hensel root `t² + t ≡ (d-1)/4 (mod 2^j)` diagonalizes `N(p, q)` to `u · v`).
* `normGaussSum_odd_prime_pow`: for odd prime `p ≠ d` and `p ∤ s`,
  `normGaussSum d (p^j) s = (p^j / d) · p^j` (diagonalize `4 N = (2p+q)² - d q²` at `j = 1`,
  plus `j → j + 2` reduction via `det [[2, 1], [1, -2 k₀]] = -d` invertible mod `p`).
-/

@[expose] public section

noncomputable section

open Complex
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private def eMod (B : ℕ) (x : ZMod B) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (B : ℂ))

private theorem eMod_intCast (B : ℕ) [NeZero B] (z : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (B : ℂ)) = eMod B (z : ZMod B) := by
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hval : ((z : ZMod B).val : ℤ) = z % (B : ℤ) := by rw [ZMod.val_intCast]
  have harg : 2 * Real.pi * Complex.I * (z : ℂ) / (B : ℂ) =
      2 * Real.pi * Complex.I * (((z : ZMod B).val : ℕ) : ℂ) / (B : ℂ) +
        ((z / (B : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z B, ← hval]
    push_cast; field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, eMod]

private theorem eMod_add (B : ℕ) [NeZero B] (x y : ZMod B) : eMod B (x + y) = eMod B x * eMod B y := by
  rw [show x = ((x.val : ℤ) : ZMod B) by simp, show y = ((y.val : ℤ) : ZMod B) by simp,
    ← Int.cast_add, ← eMod_intCast, ← eMod_intCast, ← eMod_intCast, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eMod_ne_one {B : ℕ} [NeZero B] {u : ZMod B} (hu : u ≠ 0) : eMod B u ≠ 1 := by
  intro h; rw [eMod, Complex.exp_eq_one_iff] at h; obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have h1 : (((u.val : ℕ) : ℂ) / (B : ℂ)) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
  have h3 : (u.val : ℤ) = k * (B : ℤ) := Int.cast_injective (α := ℂ) (by push_cast; rw [← h1]; field_simp)
  have hlt : (u.val : ℤ) < (B : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt u)
  have hBpos : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne B))
  have hk0 : k = 0 := by by_contra hk'; rcases lt_or_gt_of_ne hk' with _ | _ <;> nlinarith
  have hu0 : u.val = 0 := by rw [hk0, zero_mul] at h3; exact Int.ofNat.inj h3
  exact hu (by rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero])

private theorem sum_eMod_mul (B : ℕ) [NeZero B] (u : ZMod B) :
    (∑ v : ZMod B, eMod B (u * v)) = if u = 0 then (B : ℂ) else 0 := by
  split_ifs with hu
  · subst hu; simp [eMod, ZMod.card]
  · have hmul : eMod B u * ∑ v : ZMod B, eMod B (u * v) = ∑ v : ZMod B, eMod B (u * v) := by
      rw [Finset.mul_sum]; simp_rw [show ∀ v : ZMod B, eMod B u * eMod B (u * v) = eMod B (u * (v + 1)) from
        fun v ↦ by rw [← eMod_add, mul_add, mul_one, add_comm]]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod B)) (fun v ↦ eMod B (u * v))
    exact (mul_eq_zero.mp (by linear_combination hmul : (eMod B u - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (eMod_ne_one hu))

private def finEquivZMod (B : ℕ) [NeZero B] : Fin B ≃ ZMod B :=
  ⟨fun i ↦ (i.1 : ZMod B), fun x ↦ ⟨x.val, ZMod.val_lt x⟩, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2), ZMod.natCast_zmod_val⟩

private theorem normGaussSum_eq_sum_zmod (d B : ℕ) [NeZero B] (s : ℤ) :
    normGaussSum d B s = ∑ p : ZMod B, ∑ q : ZMod B,
      eMod B ((s : ZMod B) * (p ^ 2 + p * q - ((((d : ℤ) - 1) / 4 : ℤ) : ZMod B) * q ^ 2)) := by
  unfold normGaussSum; simp_rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (finEquivZMod B) _ _ fun p ↦ Fintype.sum_equiv (finEquivZMod B) _ _ fun q ↦ ?_
  rw [eMod_intCast]; congr 2; push_cast; rfl

private def splitEquiv (M K : ℕ) (hM : 0 < M) (_hK : 0 < K) : Fin M × Fin K ≃ Fin (M * K) :=
  ⟨fun ab ↦ ⟨ab.1.1 + M * ab.2.1, by have : ab.2.1 + 1 ≤ K := ab.2.2; nlinarith [ab.1.2]⟩,
   fun x ↦ (⟨x.1 % M, Nat.mod_lt x.1 hM⟩, ⟨x.1 / M, by rw [Nat.div_lt_iff_lt_mul hM]; simp [Nat.mul_comm, x.2]⟩),
   fun ab ↦ Prod.ext (Fin.ext (by dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ab.1.2]))
     (Fin.ext (by dsimp; rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ab.1.2, zero_add])),
   fun x ↦ Fin.ext (by dsimp; rw [add_comm, Nat.div_add_mod])⟩

/-- CRT multiplicativity of the quadratic norm Gauss sum `normGaussSum d B s`. -/
theorem normGaussSum_mul_coprime {d A B : ℕ} (hAB : Nat.Coprime A B) (s : ℤ) :
    normGaussSum d (A * B) s = normGaussSum d A (s * (B : ℤ)) * normGaussSum d B (s * (A : ℤ)) := by
  rcases eq_or_ne A 0 with rfl | hA; · simp [normGaussSum]
  rcases eq_or_ne B 0 with rfl | hB; · simp [normGaussSum]
  have : NeZero A := ⟨hA⟩; have : NeZero B := ⟨hB⟩; have : NeZero (A * B) := ⟨mul_ne_zero hA hB⟩
  rw [normGaussSum_eq_sum_zmod, normGaussSum_eq_sum_zmod, normGaussSum_eq_sum_zmod]
  let ψ : ZMod A × ZMod B → ZMod (A * B) := fun xy ↦
    (B : ZMod (A * B)) * (xy.1.val : ZMod (A * B)) + (A : ZMod (A * B)) * (xy.2.val : ZMod (A * B))
  have hψ_inj : Function.Injective ψ := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
    have hA' := congrArg (ZMod.castHom (dvd_mul_right A B) (ZMod A)) h
    have hB' := congrArg (ZMod.castHom (dvd_mul_left B A) (ZMod B)) h
    simp only [ψ, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, zero_add, ZMod.natCast_zmod_val] at hA' hB'
    exact Prod.ext (((ZMod.isUnit_iff_coprime B A).mpr hAB.symm).mul_left_cancel hA')
      (((ZMod.isUnit_iff_coprime A B).mpr hAB).mul_left_cancel hB')
  let e := Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [ZMod.card]⟩)
  rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  set k₀ : ℤ := ((d : ℤ) - 1) / 4
  have hterm (p₁ q₁ : ZMod A) (p₂ q₂ : ZMod B) :
      eMod (A * B) ((s : ZMod (A * B)) * (e (p₁, p₂) ^ 2 + e (p₁, p₂) * e (q₁, q₂) - (k₀ : ZMod (A * B)) * e (q₁, q₂) ^ 2)) =
      eMod A (((s * (B : ℤ) : ℤ) : ZMod A) * (p₁ ^ 2 + p₁ * q₁ - (k₀ : ZMod A) * q₁ ^ 2)) *
        eMod B (((s * (A : ℤ) : ℤ) : ZMod B) * (p₂ ^ 2 + p₂ * q₂ - (k₀ : ZMod B) * q₂ ^ 2)) := by
    set P : ℤ := (B : ℤ) * (p₁.val : ℤ) + (A : ℤ) * (p₂.val : ℤ); set Q : ℤ := (B : ℤ) * (q₁.val : ℤ) + (A : ℤ) * (q₂.val : ℤ)
    rw [show e (p₁, p₂) = (P : ZMod (A * B)) by simp [e, ψ, P], show e (q₁, q₂) = (Q : ZMod (A * B)) by simp [e, ψ, Q],
      show ((s : ZMod (A * B)) * ((P : ZMod (A * B)) ^ 2 + (P : ZMod (A * B)) * (Q : ZMod (A * B)) - (k₀ : ZMod (A * B)) * (Q : ZMod (A * B)) ^ 2)) =
        ((s * (P ^ 2 + P * Q - k₀ * Q ^ 2) : ℤ) : ZMod (A * B)) by push_cast; ring,
      show ((s * (B : ℤ) : ℤ) : ZMod A) * (p₁ ^ 2 + p₁ * q₁ - (k₀ : ZMod A) * q₁ ^ 2) =
        ((s * (B : ℤ) * ((p₁.val : ℤ) ^ 2 + (p₁.val : ℤ) * (q₁.val : ℤ) - k₀ * (q₁.val : ℤ) ^ 2) : ℤ) : ZMod A) by push_cast; simp,
      show ((s * (A : ℤ) : ℤ) : ZMod B) * (p₂ ^ 2 + p₂ * q₂ - (k₀ : ZMod B) * q₂ ^ 2) =
        ((s * (A : ℤ) * ((p₂.val : ℤ) ^ 2 + (p₂.val : ℤ) * (q₂.val : ℤ) - k₀ * (q₂.val : ℤ) ^ 2) : ℤ) : ZMod B) by push_cast; simp,
      ← eMod_intCast, ← eMod_intCast, ← eMod_intCast, ← Complex.exp_add]
    have hA0 : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA; have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB
    set C : ℤ := s * (2 * (p₁.val : ℤ) * (p₂.val : ℤ) + (p₁.val : ℤ) * (q₂.val : ℤ) + (p₂.val : ℤ) * (q₁.val : ℤ) - 2 * k₀ * (q₁.val : ℤ) * (q₂.val : ℤ))
    have harg : 2 * Real.pi * Complex.I * ((s * (P ^ 2 + P * Q - k₀ * Q ^ 2) : ℤ) : ℂ) / ((A * B : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I * ((s * (B : ℤ) * ((p₁.val : ℤ) ^ 2 + (p₁.val : ℤ) * (q₁.val : ℤ) - k₀ * (q₁.val : ℤ) ^ 2) : ℤ) : ℂ) / (A : ℂ) +
         2 * Real.pi * Complex.I * ((s * (A : ℤ) * ((p₂.val : ℤ) ^ 2 + (p₂.val : ℤ) * (q₂.val : ℤ) - k₀ * (q₂.val : ℤ) ^ 2) : ℤ) : ℂ) / (B : ℂ)) + (C : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [P, Q, C]; push_cast; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm, ← Finset.sum_mul_sum]

private lemma exists_hensel_two_pow (k₀ : ℤ) (hk₀ : (2 : ℤ) ∣ k₀) (j : ℕ) : ∃ t : ℤ, ((2 ^ j : ℕ) : ℤ) ∣ t ^ 2 + t - k₀ := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    rcases j with _ | m
    · exact ⟨0, by simpa using hk₀⟩
    · obtain ⟨t, c, hc⟩ := ih
      refine ⟨t + ((2 ^ (m + 1) : ℕ) : ℤ) * c, c * (t + 1) + ((2 ^ m : ℕ) : ℤ) * c ^ 2, ?_⟩
      push_cast; have hsq : ((2 : ℤ) ^ (m + 1)) ^ 2 = 2 ^ (m + 2) * 2 ^ m := by ring
      calc (t + 2 ^ (m + 1) * c) ^ 2 + (t + 2 ^ (m + 1) * c) - k₀
          = (t ^ 2 + t - k₀) + 2 ^ (m + 1) * c * (2 * t + 1) + (2 ^ (m + 1)) ^ 2 * c ^ 2 := by ring
        _ = 2 ^ (m + 2) * (c * (t + 1) + 2 ^ m * c ^ 2) := by rw [hc, hsq]; push_cast; ring

/-- Powers of `2`: for `d ≡ 1 (mod 8)` and odd `s`, `normGaussSum d (2^j) s = 2^j`. -/
theorem normGaussSum_two_pow {d : ℕ} (hd8 : d % 8 = 1) (j : ℕ) {s : ℤ} (hs : Odd s) :
    normGaussSum d (2 ^ j) s = ((2 ^ j : ℕ) : ℂ) := by
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j (by norm_num)⟩
  rw [normGaussSum_eq_sum_zmod]; set k₀ : ℤ := ((d : ℤ) - 1) / 4
  obtain ⟨t, ht⟩ := exists_hensel_two_pow k₀ (by dsimp [k₀]; omega) j
  have hk₀_mod : (k₀ : ZMod (2 ^ j)) = (t : ZMod (2 ^ j)) ^ 2 + (t : ZMod (2 ^ j)) := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht; push_cast at h0; linear_combination -h0
  have inv_of_cop (x : ℤ) (hx : IsCoprime x 2) : ∃ a : ZMod (2 ^ j), a * (x : ZMod (2 ^ j)) = 1 := by
    obtain ⟨a, b, hab⟩ := hx.pow_right (n := j); refine ⟨(a : ZMod (2 ^ j)), ?_⟩
    have h1 := congrArg (Int.cast : ℤ → ZMod (2 ^ j)) hab; push_cast at h1
    simpa [show ((2 : ZMod (2 ^ j)) ^ j) = 0 by norm_cast; exact ZMod.natCast_self _] using h1
  obtain ⟨a_t, hinv_t⟩ := inv_of_cop (2 * t + 1) ⟨1, -t, by ring⟩
  let e_pq : ZMod (2 ^ j) × ZMod (2 ^ j) ≃ ZMod (2 ^ j) × ZMod (2 ^ j) :=
    ⟨fun pq ↦ (pq.1 - (t : ZMod (2 ^ j)) * pq.2, pq.1 + ((t + 1 : ℤ) : ZMod (2 ^ j)) * pq.2),
     fun uv ↦ (a_t * (((t + 1 : ℤ) : ZMod (2 ^ j)) * uv.1 + (t : ZMod (2 ^ j)) * uv.2), a_t * (uv.2 - uv.1)),
     fun ⟨p, q⟩ ↦ Prod.ext (by dsimp; push_cast at hinv_t ⊢; linear_combination p * hinv_t)
       (by dsimp; push_cast at hinv_t ⊢; linear_combination q * hinv_t),
     fun ⟨u, v⟩ ↦ Prod.ext (by dsimp; push_cast at hinv_t ⊢; linear_combination u * hinv_t)
       (by dsimp; push_cast at hinv_t ⊢; linear_combination v * hinv_t)⟩
  have hsum_pq : (∑ p : ZMod (2 ^ j), ∑ q : ZMod (2 ^ j),
        eMod (2 ^ j) ((s : ZMod (2 ^ j)) * (p ^ 2 + p * q - (k₀ : ZMod (2 ^ j)) * q ^ 2))) =
      ∑ u : ZMod (2 ^ j), ∑ v : ZMod (2 ^ j), eMod (2 ^ j) (((s : ZMod (2 ^ j)) * u) * v) := by
    have hquad (p q : ZMod (2 ^ j)) : p ^ 2 + p * q - (k₀ : ZMod (2 ^ j)) * q ^ 2 = (e_pq (p, q)).1 * (e_pq (p, q)).2 := by
      dsimp [e_pq]; rw [hk₀_mod]; push_cast; ring
    rw [(Fintype.sum_prod_type (fun pq : ZMod (2 ^ j) × ZMod (2 ^ j) ↦
      eMod (2 ^ j) ((s : ZMod (2 ^ j)) * (pq.1 ^ 2 + pq.1 * pq.2 - (k₀ : ZMod (2 ^ j)) * pq.2 ^ 2)))).symm,
      (Fintype.sum_prod_type (fun uv : ZMod (2 ^ j) × ZMod (2 ^ j) ↦ eMod (2 ^ j) (((s : ZMod (2 ^ j)) * uv.1) * uv.2))).symm]
    exact Fintype.sum_equiv e_pq _ _ fun ⟨p, q⟩ ↦ by rw [hquad, mul_assoc]
  obtain ⟨m, hm⟩ := hs; obtain ⟨a_s, hinv_s⟩ := inv_of_cop s ⟨1, -m, by linarith⟩
  let e_s : ZMod (2 ^ j) ≃ ZMod (2 ^ j) := ⟨fun u ↦ (s : ZMod (2 ^ j)) * u, fun u ↦ a_s * u,
    fun u ↦ by linear_combination u * hinv_s, fun u ↦ by linear_combination u * hinv_s⟩
  rw [hsum_pq, Fintype.sum_equiv e_s (fun u ↦ ∑ v : ZMod (2 ^ j), eMod (2 ^ j) (((s : ZMod (2 ^ j)) * u) * v))
    (fun u ↦ ∑ v : ZMod (2 ^ j), eMod (2 ^ j) (u * v)) (fun _ ↦ rfl)]
  simp_rw [sum_eMod_mul]; simp

private lemma quadExpSum_prime_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, eMod p (a * x ^ 2) = (quadraticChar (ZMod p) a : ℂ) * ∑ x : ZMod p, eMod p (x ^ 2) := by
  have hp_rc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp2
  have hfib (f : ZMod p → ℂ) : ∑ x : ZMod p, f (x ^ 2) = ∑ y : ZMod p, (1 + (quadraticChar (ZMod p) y : ℂ)) * f y := by
    rw [show ∑ x : ZMod p, f (x ^ 2) = ∑ y : ZMod p, ∑ x : ZMod p, if x ^ 2 = y then f y else 0 by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ by simp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y) = {x : ZMod p | x ^ 2 = y}.toFinset := by ext; simp
    have hc : ((Finset.card {x : ZMod p | x ^ 2 = y}.toFinset : ℕ) : ℂ) =
        ((quadraticChar (ZMod p) y + 1 : ℤ) : ℂ) := by exact_mod_cast quadraticChar_card_sqrts hp_rc y
    rw [hset, hc]; push_cast; ring
  have expand (c : ZMod p) (hc : c ≠ 0) : ∑ x : ZMod p, eMod p (c * x ^ 2) =
      (quadraticChar (ZMod p) c : ℂ) * ∑ z : ZMod p, (quadraticChar (ZMod p) z : ℂ) * eMod p z := by
    rw [hfib (fun y ↦ eMod p (c * y)), ← Equiv.sum_comp (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc))]
    have hc_inv : quadraticChar (ZMod p) c⁻¹ = quadraticChar (ZMod p) c := by
      have hmul : quadraticChar (ZMod p) c⁻¹ * quadraticChar (ZMod p) c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      rcases quadraticChar_dichotomy hc with h | h <;> rw [h] at hmul <;> linarith
    have hsum0 : ∑ z : ZMod p, eMod p z = 0 := by
      have h := sum_eMod_mul p 1; simp only [one_mul] at h; split_ifs at h with h0; exact absurd h0 one_ne_zero; exact h
    have hcancel : ∀ z : ZMod p, c * (c⁻¹ * z) = z := fun z ↦ mul_inv_cancel_left₀ hc z
    simp only [Equiv.mulLeft₀_apply, hcancel, add_mul, one_mul, Finset.sum_add_distrib, hsum0,
      zero_add, map_mul, hc_inv, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  have h1 := expand 1 one_ne_zero; simp only [one_mul, map_one, Int.cast_one] at h1; rw [expand a ha, h1]

private lemma quadExpSum_prime_one_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ x : ZMod p, eMod p (x ^ 2)) ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hsum : ∑ x : ZMod p, eMod p (x ^ 2) = ∑ r ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / (p : ℂ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv (finEquivZMod p) _ _ fun r ↦ ?_).symm; dsimp [finEquivZMod]
    rw [show (r.1 : ℂ) ^ 2 = (((r.1 : ℤ) ^ 2 : ℤ) : ℂ) by push_cast; rfl, eMod_intCast]; push_cast; rfl
  rw [hsum, TauCeti.sum_range_cexp_two_pi_I_sq_div p, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four, hp_odd]
  have hI4 : (-Complex.I) ^ 4 = 1 := by ring_nf; rw [Complex.I_pow_four]
  have hIp : (-Complex.I) ^ p = (-Complex.I) ^ (p % 4) := by conv_lhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  have hsqrt : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  rw [hIp]; rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · rw [h1]; simp only [pow_one, ↓reduceIte]
    calc ((1 + Complex.I) / 2 * (1 + -Complex.I) * (Real.sqrt p : ℂ)) ^ 2 = ((Real.sqrt p : ℂ) ^ 2) * ((1 - Complex.I ^ 2) / 2) ^ 2 := by ring
      _ = ((if (1 : ℕ) = 0 then (0 : ℤ) else 1 : ℤ) : ℂ) * (p : ℂ) := by rw [hsqrt, Complex.I_sq]; norm_num
  · rw [h3]; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [show (-Complex.I) ^ 3 = Complex.I by linear_combination -Complex.I * Complex.I_sq]
    calc ((1 + Complex.I) / 2 * (1 + Complex.I) * (Real.sqrt p : ℂ)) ^ 2 = ((Real.sqrt p : ℂ) ^ 2) * ((1 + 2 * Complex.I + Complex.I ^ 2) / 2) ^ 2 := by ring
      _ = ((if (1 : ℕ) = 0 then (0 : ℤ) else -1 : ℤ) : ℂ) * (p : ℂ) := by rw [hsqrt, Complex.I_sq]; simp

private lemma normGaussSum_odd_prime {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (hd8 : d % 8 = 1)
    (hp2 : p ≠ 2) (hpd : p ≠ d) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) :
    normGaussSum d p s = (legendreSym d (p : ℤ) : ℂ) * (p : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [normGaussSum_eq_sum_zmod]; set k₀ : ℤ := ((d : ℤ) - 1) / 4
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))).elim (Nat.Prime.ne_one Fact.out) hp2
  have h4_ne : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  have hs_ne : (s : ZMod p) ≠ 0 := fun h ↦ hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  have hd_ne : (d : ZMod p) ≠ 0 := fun h ↦ ((Nat.dvd_prime Fact.out).mp ((ZMod.natCast_eq_zero_iff d p).mp (by simpa using h))).elim (Nat.Prime.ne_one Fact.out) hpd
  set s' : ZMod p := (s : ZMod p) * (4 : ZMod p)⁻¹
  have hs'_ne : s' ≠ 0 := mul_ne_zero hs_ne (inv_ne_zero h4_ne)
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    ⟨fun xy ↦ (2 * xy.1 + xy.2, xy.2), fun uv ↦ ((2 : ZMod p)⁻¹ * (uv.1 - uv.2), uv.2),
     fun ⟨x, y⟩ ↦ by ext <;> dsimp; rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul],
     fun ⟨u, v⟩ ↦ by ext <;> dsimp; rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul, sub_add_cancel]⟩
  have hquad (x y : ZMod p) : (s : ZMod p) * (x ^ 2 + x * y - (k₀ : ZMod p) * y ^ 2) = s' * (e (x, y)).1 ^ 2 + (-s' * (d : ZMod p)) * (e (x, y)).2 ^ 2 := by
    dsimp [e]; rw [show (s : ZMod p) = s' * 4 by dsimp [s']; rw [mul_assoc, inv_mul_cancel₀ h4_ne, mul_one]]
    have hd_mod : (d : ZMod p) = 4 * (k₀ : ZMod p) + 1 := by
      have h' : ((d : ℤ) : ZMod p) = ((4 * k₀ + 1 : ℤ) : ZMod p) := by rw [show 4 * k₀ + 1 = (d : ℤ) by dsimp [k₀]; omega]
      push_cast at h'; exact h'
    rw [hd_mod]; ring
  have hsum : (∑ x : ZMod p, ∑ y : ZMod p, eMod p ((s : ZMod p) * (x ^ 2 + x * y - (k₀ : ZMod p) * y ^ 2))) =
      (∑ u : ZMod p, eMod p (s' * u ^ 2)) * (∑ v : ZMod p, eMod p ((-s' * (d : ZMod p)) * v ^ 2)) := by
    rw [(Fintype.sum_prod_type (fun xy : ZMod p × ZMod p ↦ eMod p ((s : ZMod p) * (xy.1 ^ 2 + xy.1 * xy.2 - (k₀ : ZMod p) * xy.2 ^ 2)))).symm]
    exact (Fintype.sum_equiv e _ (fun uv ↦ eMod p (s' * uv.1 ^ 2) * eMod p ((-s' * (d : ZMod p)) * uv.2 ^ 2)) fun ⟨x, y⟩ ↦ by rw [hquad, eMod_add]).trans (by rw [Fintype.sum_prod_type, Finset.sum_mul_sum])
  rw [hsum, quadExpSum_prime_eq_zmod hp2 s' hs'_ne, quadExpSum_prime_eq_zmod hp2 (-s' * (d : ZMod p)) (mul_ne_zero (neg_ne_zero.mpr hs'_ne) hd_ne)]
  have hq_sq (t : ZMod p) (ht : t ≠ 0) : quadraticChar (ZMod p) t * quadraticChar (ZMod p) (-t * (d : ZMod p)) = legendreSym p (-1) * legendreSym d (p : ℤ) := by
    rw [show -t * (d : ZMod p) = (-1) * t * (d : ZMod p) by ring, map_mul, map_mul]
    have hsq : quadraticChar (ZMod p) t * quadraticChar (ZMod p) t = 1 := by simpa [pow_two] using quadraticChar_sq_one ht
    have hd_rec : quadraticChar (ZMod p) (d : ZMod p) = legendreSym d (p : ℤ) := by
      rw [show quadraticChar (ZMod p) (d : ZMod p) = legendreSym p (d : ℤ) by simp [legendreSym], ← legendreSym.quadratic_reciprocity_one_mod_four (by omega : d % 4 = 1) hp2]
    rw [hd_rec, show quadraticChar (ZMod p) (-1) = legendreSym p (-1) by simp [legendreSym]]
    linear_combination (legendreSym p (-1) * legendreSym d (p : ℤ)) * hsq
  have hneg1_sq : (legendreSym p (-1) : ℤ) * (legendreSym p (-1) : ℤ) = 1 := by simpa [pow_two] using legendreSym.sq_one p (a := -1) (by simp)
  rw [mul_mul_mul_comm, ← pow_two, quadExpSum_prime_one_sq hp2, ← mul_assoc]
  calc ((quadraticChar (ZMod p) s' : ℂ) * (quadraticChar (ZMod p) (-s' * (d : ZMod p)) : ℂ)) * (legendreSym p (-1) : ℂ) * (p : ℂ)
      = (((quadraticChar (ZMod p) s' * quadraticChar (ZMod p) (-s' * (d : ZMod p)) : ℤ) * legendreSym p (-1) : ℤ) : ℂ) * (p : ℂ) := by push_cast; ring
    _ = (((legendreSym p (-1) * legendreSym p (-1) : ℤ) * legendreSym d (p : ℤ) : ℤ) : ℂ) * (p : ℂ) := by rw [hq_sq s' hs'_ne]; push_cast; ring
    _ = (legendreSym d (p : ℤ) : ℂ) * (p : ℂ) := by rw [hneg1_sq, one_mul]

private lemma normGaussSum_odd_prime_pow_succ_succ {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd8 : d % 8 = 1) (hpd : p ≠ d) (j : ℕ) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) :
    normGaussSum d (p ^ (j + 2)) s = ((p : ℂ) ^ 2) * normGaussSum d (p ^ j) s := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; have : NeZero p := ⟨hp_pos.ne'⟩
  have hM_pos : 0 < p ^ (j + 1) := pow_pos hp_pos _; have hpj_pos : 0 < p ^ j := pow_pos hp_pos _
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  set k₀ : ℤ := ((d : ℤ) - 1) / 4; have hk₀ : 4 * k₀ + 1 = (d : ℤ) := by dsimp [k₀]; omega
  let F : ℕ → ℤ → ℤ → ℂ := fun B x y ↦ Complex.exp (2 * Real.pi * Complex.I * (((s * (x ^ 2 + x * y - k₀ * y ^ 2)) : ℤ) : ℂ) / (B : ℂ))
  have hL : normGaussSum d (p ^ (j + 2)) s = ∑ x : Fin (p ^ (j + 1) * p), ∑ y : Fin (p ^ (j + 1) * p), F (p ^ (j + 2)) x.1 y.1 := by
    unfold normGaussSum; rw [pow_succ p (j + 1)]; simp_rw [← Fin.sum_univ_eq_sum_range]; rfl
  have hR : normGaussSum d (p ^ j) s = ∑ x : Fin (p ^ j), ∑ y : Fin (p ^ j), F (p ^ j) x.1 y.1 := by
    unfold normGaussSum; simp_rw [← Fin.sum_univ_eq_sum_range]; rfl
  let eSplit := splitEquiv (p ^ (j + 1)) p hM_pos hp_pos
  rw [hL, hR, ← Equiv.sum_comp eSplit]; simp_rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hterm (x₀ : Fin (p ^ (j + 1))) (x₁ : Fin p) (y₀ : Fin (p ^ (j + 1))) (y₁ : Fin p) :
      F (p ^ (j + 2)) (eSplit (x₀, x₁)).1 (eSplit (y₀, y₁)).1 = F (p ^ (j + 2)) x₀.1 y₀.1 *
        eMod p ((s : ZMod p) * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ) : ℤ) : ZMod p) * (x₁.1 : ZMod p)) *
        eMod p ((s : ZMod p) * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ) : ℤ) : ZMod p) * (y₁.1 : ZMod p)) := by
    set M : ℤ := ((p ^ (j + 1) : ℕ) : ℤ); set Q₀ : ℤ := (x₀.1 : ℤ) ^ 2 + (x₀.1 : ℤ) * (y₀.1 : ℤ) - k₀ * (y₀.1 : ℤ) ^ 2
    set Q₁ : ℤ := (x₁.1 : ℤ) ^ 2 + (x₁.1 : ℤ) * (y₁.1 : ℤ) - k₀ * (y₁.1 : ℤ) ^ 2
    have hpoly : ((x₀.1 : ℤ) + M * (x₁.1 : ℤ)) ^ 2 + ((x₀.1 : ℤ) + M * (x₁.1 : ℤ)) * ((y₀.1 : ℤ) + M * (y₁.1 : ℤ)) -
        k₀ * ((y₀.1 : ℤ) + M * (y₁.1 : ℤ)) ^ 2 = Q₀ + M * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) * (x₁.1 : ℤ) + ((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) * (y₁.1 : ℤ)) + M ^ 2 * Q₁ := by
      dsimp [Q₀, Q₁]; ring
    dsimp [F]
    rw [show ((eSplit (x₀, x₁)).1 : ℤ) = (x₀.1 : ℤ) + M * (x₁.1 : ℤ) by dsimp [eSplit, splitEquiv, M],
      show ((eSplit (y₀, y₁)).1 : ℤ) = (y₀.1 : ℤ) + M * (y₁.1 : ℤ) by dsimp [eSplit, splitEquiv, M], hpoly,
      show ((s : ZMod p) * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ) : ℤ) : ZMod p) * (x₁.1 : ZMod p)) = ((s * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) * (x₁.1 : ℤ)) : ℤ) : ZMod p) by push_cast; ring,
      show ((s : ZMod p) * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ) : ℤ) : ZMod p) * (y₁.1 : ZMod p)) = ((s * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) * (y₁.1 : ℤ)) : ℤ) : ZMod p) by push_cast; ring,
      ← eMod_intCast, ← eMod_intCast, ← Complex.exp_add, ← Complex.exp_add]
    have hM2c : (M : ℂ) ^ 2 = (p : ℂ) ^ (j + 2) * (p : ℂ) ^ j := by dsimp [M]; push_cast; ring
    have harg : 2 * Real.pi * Complex.I * ((s * (Q₀ + M * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) * (x₁.1 : ℤ) +
          ((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) * (y₁.1 : ℤ)) + M ^ 2 * Q₁) : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I * ((s * Q₀ : ℤ) : ℂ) / ((p ^ (j + 2) : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((s * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) * (x₁.1 : ℤ)) : ℤ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((s * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) * (y₁.1 : ℤ)) : ℤ) : ℂ) / (p : ℂ)) +
          ((s * ((p ^ j : ℕ) : ℤ) * Q₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; rw [hM2c]; dsimp [M]; push_cast; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hs_ne : (s : ZMod p) ≠ 0 := fun h ↦ hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  have sum_fin (u : ZMod p) : (∑ v : Fin p, eMod p (u * (v.1 : ZMod p))) = if u = 0 then (p : ℂ) else 0 :=
    (Fintype.sum_equiv (finEquivZMod p) _ _ (fun _ ↦ rfl)).trans (sum_eMod_mul p u)
  have hinner (x₀ y₀ : Fin (p ^ (j + 1))) :
      (∑ x₁ : Fin p, ∑ y₁ : Fin p, F (p ^ (j + 2)) x₀.1 y₀.1 *
        eMod p ((s : ZMod p) * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ) : ℤ) : ZMod p) * (x₁.1 : ZMod p)) *
        eMod p ((s : ZMod p) * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ) : ℤ) : ZMod p) * (y₁.1 : ZMod p))) =
      if p ∣ x₀.1 ∧ p ∣ y₀.1 then (p : ℂ) ^ 2 * F (p ^ (j + 2)) x₀.1 y₀.1 else 0 := by
    have hfact (c : ℂ) (A B : Fin p → ℂ) : (∑ x₁, ∑ y₁, c * A x₁ * B y₁) = c * (∑ x₁, A x₁) * (∑ y₁, B y₁) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact, sum_fin, sum_fin]
    have hiff : ((s : ZMod p) * ((2 * (x₀.1 : ℤ) + (y₀.1 : ℤ) : ℤ) : ZMod p) = 0 ∧
        (s : ZMod p) * (((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ) : ℤ) : ZMod p) = 0) ↔ (p ∣ x₀.1 ∧ p ∣ y₀.1) := by
      constructor
      · rintro ⟨hA, hB⟩
        have hA0 := (mul_eq_zero.mp hA).resolve_left hs_ne; have hB0 := (mul_eq_zero.mp hB).resolve_left hs_ne
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hA0 hB0
        have hdx : (p : ℤ) ∣ (d : ℤ) * (x₀.1 : ℤ) := by
          rw [show (d : ℤ) * (x₀.1 : ℤ) = 2 * k₀ * (2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) + ((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) by rw [← hk₀]; ring]
          exact dvd_add (dvd_mul_of_dvd_right hA0 _) hB0
        have hdy : (p : ℤ) ∣ (d : ℤ) * (y₀.1 : ℤ) := by
          rw [show (d : ℤ) * (y₀.1 : ℤ) = (2 * (x₀.1 : ℤ) + (y₀.1 : ℤ)) - 2 * ((x₀.1 : ℤ) - 2 * k₀ * (y₀.1 : ℤ)) by rw [← hk₀]; ring]
          exact dvd_sub hA0 (dvd_mul_of_dvd_right hB0 _)
        have hpd_dvd : ¬ (p : ℤ) ∣ (d : ℤ) := fun h ↦ ((Nat.dvd_prime Fact.out).mp (Int.natCast_dvd_natCast.mp h)).elim (Nat.Prime.ne_one Fact.out) hpd
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
        exact ⟨Int.natCast_dvd_natCast.mp ((hp_int.dvd_or_dvd hdx).resolve_left hpd_dvd),
          Int.natCast_dvd_natCast.mp ((hp_int.dvd_or_dvd hdy).resolve_left hpd_dvd)⟩
      · rintro ⟨hx, hy⟩
        have hx0 : ((x₀.1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hx
        have hy0 : ((y₀.1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hy
        push_cast; simp [hx0, hy0]
    split_ifs with h1 h2 h3 <;> simp_all; ring
  simp_rw [hterm]; rw [Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_comm]; simp_rw [hinner]
  let eSmall : Fin p × Fin (p ^ j) ≃ Fin (p ^ (j + 1)) :=
    (splitEquiv p (p ^ j) hp_pos hpj_pos).trans (Fin.castOrderIso (pow_succ' p j).symm).toEquiv
  rw [← Equiv.sum_comp eSmall]; simp_rw [← Equiv.sum_comp eSmall, Fintype.sum_prod_type]
  have hdvd_iff (a : Fin p) (x₂ : Fin (p ^ j)) : p ∣ (eSmall (a, x₂)).1 ↔ a = 0 := by
    have ha : (eSmall (a, x₂)).1 = a.1 + p * x₂.1 := rfl
    rw [ha, Nat.dvd_add_left (dvd_mul_right p x₂.1), Fin.ext_iff]
    exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h a.2, fun h ↦ by rw [h]; exact dvd_zero p⟩
  have hcollapse (a : Fin p) (x₂ : Fin (p ^ j)) (b : Fin p) (y₂ : Fin (p ^ j)) :
      (if p ∣ (eSmall (a, x₂)).1 ∧ p ∣ (eSmall (b, y₂)).1 then
        (p : ℂ) ^ 2 * F (p ^ (j + 2)) (eSmall (a, x₂)).1 (eSmall (b, y₂)).1 else 0) =
      if a = 0 ∧ b = 0 then (p : ℂ) ^ 2 * F (p ^ j) x₂.1 y₂.1 else 0 := by
    simp only [hdvd_iff a x₂, hdvd_iff b y₂]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; dsimp [F]; congr 1
      rw [show ((eSmall (0, x₂)).1 : ℤ) = (p : ℤ) * (x₂.1 : ℤ) by change ((0 + p * x₂.1 : ℕ) : ℤ) = _; simp,
        show ((eSmall (0, y₂)).1 : ℤ) = (p : ℤ) * (y₂.1 : ℤ) by change ((0 + p * y₂.1 : ℕ) : ℤ) = _; simp,
        show ((p ^ (j + 2) : ℕ) : ℂ) = (p : ℂ) ^ 2 * ((p ^ j : ℕ) : ℂ) by push_cast; ring]
      push_cast; field_simp
    · rfl
  simp_rw [hcollapse]
  rw [Finset.sum_eq_single (0 : Fin p) (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp_rw [true_and]
  rw [Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_eq_single (0 : Fin p) (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp [Finset.mul_sum]

/-- Odd prime powers `p ≠ d`: `normGaussSum d (p^j) s = (p^j / d) · p^j` for `p ∤ s`. -/
theorem normGaussSum_odd_prime_pow {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (hd8 : d % 8 = 1)
    (hp2 : p ≠ 2) (hpd : p ≠ d) (j : ℕ) {s : ℤ} (hs : ¬ (p : ℤ) ∣ s) :
    normGaussSum d (p ^ j) s = (legendreSym d ((p ^ j : ℕ) : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [normGaussSum]
    | 1 => simpa using normGaussSum_odd_prime hd8 hp2 hpd hs
    | k + 2 =>
      rw [normGaussSum_odd_prime_pow_succ_succ hd8 hpd k hs, ih k (by omega)]
      have hleg : legendreSym d ((p ^ (k + 2) : ℕ) : ℤ) = legendreSym d ((p ^ k : ℕ) : ℤ) := by
        have hp_ne : ((p : ℤ) : ZMod d) ≠ 0 := fun h ↦ by
          have hd_dvd : d ∣ p := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
          exact ((Nat.dvd_prime Fact.out).mp hd_dvd).elim (Nat.Prime.ne_one Fact.out) (fun h1 ↦ hpd h1.symm)
        push_cast; rw [pow_add, legendreSym.mul, legendreSym.sq_one' d hp_ne, mul_one]
      rw [hleg]; push_cast; ring

end Lib.HilbertGalois.Rational
