module

public import Lib.HilbertGalois.Rational.KernelCharDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Mathlib.Algebra.Order.Star.Int
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Lemma

/-!
# Finite Gauss sum factorization and nonvanishing

* `kernelGaussSum_eq_mul_bcChar`: `G_tot(n) = G_tot(1) · ε(n)` for all `n : ℕ`, where
  `ε = kernelBCChar d 𝔫 ψ` (imprimitive mod `N d`, vanishing at `d` and all `p ∣ N`).
* `kernelGaussSum_one_ne_zero`: `G_tot(1) ≠ 0` whenever `d` is prime,
  `d ≡ 1 (mod 8)`, and `d ∤ N` (via CRT into `ZMod f_ψ × ZMod P₀ × ZMod d` and
  `DirichletCharacter.norm_gaussSum_stdAddChar`).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Lib.HilbertModularForms
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private lemma crt_bijective (A B : ℕ) [NeZero A] [NeZero B] (hAB : Nat.Coprime A B) :
    Function.Bijective (fun p : ZMod A × ZMod B ↦ ((p.1.val * B + p.2.val * A : ℕ) : ZMod (A * B))) := by
  have : NeZero (A * B) := ⟨mul_ne_zero (NeZero.ne A) (NeZero.ne B)⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq ↦ ?_, by simp⟩
  have hA : p.1 * (B : ZMod A) = q.1 * (B : ZMod A) := by
    simpa [map_add, map_mul, ZMod.natCast_zmod_val, ZMod.natCast_self] using
      congrArg (ZMod.castHom (dvd_mul_right A B) (ZMod A)) hpq
  have hB : p.2 * (A : ZMod B) = q.2 * (A : ZMod B) := by
    simpa [map_add, map_mul, ZMod.natCast_zmod_val, ZMod.natCast_self] using
      congrArg (ZMod.castHom (dvd_mul_left B A) (ZMod B)) hpq
  exact Prod.ext ((ZMod.isUnit_iff_coprime B A).mpr hAB.symm |>.mul_right_cancel hA)
    ((ZMod.isUnit_iff_coprime A B).mpr hAB |>.mul_right_cancel hB)

private lemma sum_zmod_mul_crt {A B : ℕ} [NeZero A] [NeZero B] (hAB : Nat.Coprime A B)
    (g : ZMod (A * B) → ℂ) :
    ∑ s : ZMod (A * B), g s = ∑ x : ZMod A, ∑ y : ZMod B, g ((x.val * B + y.val * A : ℕ) : ZMod (A * B)) := by
  rw [← Fintype.sum_prod_type']; exact (Fintype.sum_bijective _ (crt_bijective A B hAB) _ _ fun _ ↦ rfl).symm

private noncomputable def quadCharℂ (d : ℕ) [Fact d.Prime] : MulChar (ZMod d) ℂ :=
  (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)

private lemma quadCharℂ_isQuadratic (d : ℕ) [Fact d.Prime] : (quadCharℂ d).IsQuadratic := fun a ↦ by
  rcases (quadraticChar_isQuadratic (ZMod d)) a with h | h | h <;> simp [quadCharℂ, h]

private lemma quadCharℂ_ne_one {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) : quadCharℂ d ≠ 1 := by
  have hd2 : d ≠ 2 := by omega
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  intro h; have h1 : quadCharℂ d a = (1 : MulChar (ZMod d) ℂ) a := by rw [h]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  simp [quadCharℂ, ha, MulChar.one_apply ha0.isUnit] at h1; norm_num at h1

private lemma gaussSum_quadCharℂ_mulShift {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (n : ℕ) :
    gaussSum (quadCharℂ d) (ZMod.stdAddChar.mulShift (n : ZMod d)) =
      (legendreSym d (n : ℤ) : ℂ) * gaussSum (quadCharℂ d) ZMod.stdAddChar := by
  by_cases hn : (n : ZMod d) = 0
  · rw [hn, AddChar.mulShift_zero, gaussSum_one_right (quadCharℂ_ne_one hd8),
      (legendreSym.eq_zero_iff d n).mpr (by simpa using hn)]; simp
  · have hu : IsUnit (n : ZMod d) := Ne.isUnit hn
    rw [← hu.unit_spec, gaussSum_mulShift_eq, (quadCharℂ_isQuadratic d).inv, hu.unit_spec]
    congr 1; simp [quadCharℂ, legendreSym]

private lemma star_dirichlet_eq_inv {M : ℕ} [NeZero M] (η : DirichletCharacter ℂ M) (a : ZMod M) :
    starRingEnd ℂ (η a) = η⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm : ‖η a‖ = 1 := by
      rw [← ha.unit_spec]
      have hk : (η (ha.unit : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hk, norm_one])
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj hnorm]
  · rw [MulChar.map_nonunit η ha, map_zero, MulChar.map_nonunit η⁻¹ ha]

private lemma stdAddChar_nat_mul_eq_exp (M n : ℕ) [NeZero M] (u : ZMod M) :
    ZMod.stdAddChar ((n : ZMod M) * u) =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / (M : ℂ))) := by
  rw [show (n : ZMod M) * u = (((n * u.val : ℕ) : ℤ) : ZMod M) by simp, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma exp_crt_split (A B : ℕ) [NeZero A] [NeZero B] (n : ℕ) (x : ZMod A) (y : ZMod B) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((x.val * B + y.val * A : ℕ) : ℂ) / ((A * B : ℕ) : ℂ))) =
      ZMod.stdAddChar ((n : ZMod A) * x) * ZMod.stdAddChar ((n : ZMod B) * y) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have harg : 2 * Real.pi * Complex.I * ((n : ℂ) * ((x.val * B + y.val * A : ℕ) : ℂ) / ((A * B : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((n : ℂ) * (x.val : ℂ) / (A : ℂ)) +
      2 * Real.pi * Complex.I * ((n : ℂ) * (y.val : ℂ) / (B : ℂ)) := by push_cast; field_simp
  rw [harg, Complex.exp_add, stdAddChar_nat_mul_eq_exp, stdAddChar_nat_mul_eq_exp]

private lemma zmod_crt_dvd_sub {A B : ℕ} [NeZero A] [NeZero B] (x : ZMod A) (y : ZMod B) :
    ((A * B : ℕ) : ℤ) ∣ ((((x.val * B + y.val * A : ℕ) : ZMod (A * B)).val : ℤ) - ((x.val : ℤ) * B + (y.val : ℤ) * A)) := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; simp

private lemma exp_zmod_periodic (M : ℕ) [NeZero M] (n : ℕ) {s₁ s₂ : ℤ} (h : (M : ℤ) ∣ s₁ - s₂) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s₁ : ℂ) / (M : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s₂ : ℂ) / (M : ℂ))) := by
  obtain ⟨k, hk⟩ := h; have hs₁ : s₁ = s₂ + k * M := by linarith
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have harg : 2 * Real.pi * Complex.I * ((n : ℂ) * (s₁ : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((n : ℂ) * (s₂ : ℂ) / (M : ℂ)) + ((n : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hs₁]; push_cast; field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdAddChar_crt_split (A B : ℕ) [NeZero A] [NeZero B] (n : ℕ) (x : ZMod A) (y : ZMod B) :
    have : NeZero (A * B) := ⟨mul_ne_zero (NeZero.ne A) (NeZero.ne B)⟩
    ZMod.stdAddChar ((n : ZMod (A * B)) * ((x.val * B + y.val * A : ℕ) : ZMod (A * B))) =
      ZMod.stdAddChar ((n : ZMod A) * x) * ZMod.stdAddChar ((n : ZMod B) * y) := by
  intro _; let z : ZMod (A * B) := ((x.val * B + y.val * A : ℕ) : ZMod (A * B))
  rw [stdAddChar_nat_mul_eq_exp, ← Int.cast_natCast z.val, exp_zmod_periodic (A * B) n (zmod_crt_dvd_sub x y)]
  simpa using exp_crt_split A B n x y

private lemma prime_dvd_add_mul_iff {p : ℕ} (hp : p.Prime) {M s u v A B : ℤ}
    (hMs : M ∣ s - (u * A + v * B)) (hpM : (p : ℤ) ∣ M) (hpA : (p : ℤ) ∣ A) (hpB : ¬ (p : ℤ) ∣ B) :
    ((p : ℤ) ∣ s) ↔ ((p : ℤ) ∣ v) := by
  rw [Int.dvd_iff_dvd_of_dvd_sub (dvd_trans hpM hMs)]
  have h1 : (p : ℤ) ∣ u * A := dvd_mul_of_dvd_right hpA u
  have h2 : ((p : ℤ) ∣ u * A + v * B) ↔ ((p : ℤ) ∣ v * B) :=
    ⟨fun h ↦ (Int.dvd_add_right h1).mp h, fun h ↦ dvd_add h1 h⟩
  rw [h2, (Nat.prime_iff_prime_int.mp hp).dvd_mul]; simp only [hpB, or_false]

private lemma prod_filter_gaussSum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ∀ (P : ℕ) [NeZero P], P = S.prod (fun p ↦ p) →
    ∑ b : ZMod P, (∏ p ∈ S, if (p : ℤ) ∣ (b.val : ℤ) then ((p : ℂ) - 1) else -1) *
        ZMod.stdAddChar ((n : ZMod P) * b) = ∏ p ∈ S, if p ∣ n then (0 : ℂ) else (p : ℂ) := by
  induction S using Finset.induction_on with
  | empty => intro P _ hP; simp only [Finset.prod_empty] at hP ⊢; subst hP; rw [Fintype.sum_subsingleton _ 0]; simp
  | @insert p S' hp_not ih =>
    intro P _ hP
    have hp : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (S'.prod (fun q ↦ q)) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hS' q hq).ne_zero⟩
    have hcop : Nat.Coprime p (S'.prod (fun q ↦ q)) :=
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hS' q hq)).mpr (fun h ↦ hp_not (h ▸ hq))
    rw [Finset.prod_insert hp_not] at hP ⊢; subst hP; rw [sum_zmod_mul_crt hcop]
    have hterm : ∀ (x : ZMod p) (y : ZMod (S'.prod (fun q ↦ q))),
        (∏ q ∈ insert p S', if (q : ℤ) ∣ ((((x.val * S'.prod (fun q ↦ q) + y.val * p : ℕ) :
            ZMod (p * S'.prod (fun q ↦ q))).val : ℤ)) then ((q : ℂ) - 1) else -1) *
          ZMod.stdAddChar ((n : ZMod (p * S'.prod (fun q ↦ q))) *
            ((x.val * S'.prod (fun q ↦ q) + y.val * p : ℕ) : ZMod (p * S'.prod (fun q ↦ q)))) =
        ((if x = 0 then (p : ℂ) - 1 else -1) * ZMod.stdAddChar ((n : ZMod p) * x)) *
        ((∏ q ∈ S', if (q : ℤ) ∣ (y.val : ℤ) then ((q : ℂ) - 1) else -1) *
          ZMod.stdAddChar ((n : ZMod (S'.prod (fun q ↦ q))) * y)) := by
      intro x y; let P' := S'.prod (fun q ↦ q)
      let b : ZMod (p * P') := ((x.val * P' + y.val * p : ℕ) : ZMod (p * P'))
      have hb_dvd : ((p * P' : ℕ) : ℤ) ∣ (b.val : ℤ) - ((y.val : ℤ) * p + (x.val : ℤ) * P') := by
        rw [add_comm ((y.val : ℤ) * p)]; exact zmod_crt_dvd_sub x y
      have hdvd_p : ((p : ℤ) ∣ (b.val : ℤ)) ↔ x = 0 := by
        have hnot : ¬ (p : ℤ) ∣ (P' : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hcop
        rw [prime_dvd_add_mul_iff hp hb_dvd (Int.ofNat_dvd.mpr (dvd_mul_right p P')) (dvd_refl _) hnot,
          Int.ofNat_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      have hdvd_q : ∀ q ∈ S', ((q : ℤ) ∣ (b.val : ℤ)) ↔ ((q : ℤ) ∣ (y.val : ℤ)) := fun q hq ↦
        prime_dvd_add_mul_iff (hS' q hq) (zmod_crt_dvd_sub x y)
          (Int.ofNat_dvd.mpr (dvd_trans (Finset.dvd_prod_of_mem _ hq) (dvd_mul_left P' p)))
          (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hq))
          (fun hd ↦ hp_not ((Nat.prime_dvd_prime_iff_eq (hS' q hq) hp).mp (Int.ofNat_dvd.mp hd) ▸ hq))
      dsimp only [b, P'] at hdvd_p hdvd_q
      have hprod_S' : (∏ q ∈ S', if (q : ℤ) ∣ ((((x.val * S'.prod (fun q ↦ q) + y.val * p : ℕ) :
            ZMod (p * S'.prod (fun q ↦ q))).val : ℤ)) then ((q : ℂ) - 1) else -1) =
          ∏ q ∈ S', if (q : ℤ) ∣ (y.val : ℤ) then ((q : ℂ) - 1) else -1 :=
        Finset.prod_congr rfl fun q hq ↦ by simp only [hdvd_q q hq]
      rw [Finset.prod_insert hp_not]; simp only [hdvd_p]; rw [hprod_S', stdAddChar_crt_split p P' n x y]; ring
    simp_rw [hterm, ← Finset.sum_mul_sum, ih hS' (S'.prod (fun q ↦ q)) rfl]; congr 1
    have hsplit : ∑ x : ZMod p, (if x = 0 then (p : ℂ) - 1 else -1) * ZMod.stdAddChar ((n : ZMod p) * x) =
        (∑ x : ZMod p, (if x = 0 then (p : ℂ) else 0) * ZMod.stdAddChar ((n : ZMod p) * x)) -
        ∑ x : ZMod p, ZMod.stdAddChar.mulShift (n : ZMod p) x := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [AddChar.mulShift_apply]; split_ifs <;> ring
    rw [hsplit, show ∑ x : ZMod p, (if x = 0 then (p : ℂ) else 0) * ZMod.stdAddChar ((n : ZMod p) * x) = p by simp]
    by_cases hpn : p ∣ n
    · simp [(ZMod.natCast_eq_zero_iff n p).mpr hpn, hpn]
    · have hn0 : (n : ZMod p) ≠ 0 := fun h ↦ hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
      simp only [hpn, ite_false]; rw [AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hn0), sub_zero]

private lemma kernelLevelWeight_congr_f' (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {c c' : ℤ} (h : (kernelModulus 𝔫 ψ : ℤ) ∣ c' - c) : kernelLevelWeight 𝔫 ψ c' = kernelLevelWeight 𝔫 ψ c := by
  simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left (by simpa using h)

private lemma kernelGaussSum_u_factor (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ)
    [NeZero (Ideal.absNorm 𝔫.1)] [NeZero (ratDirichletChar 𝔫 ψ).conductor] [NeZero (kernelUnramRad 𝔫 ψ)]
    [NeZero (kernelModulus 𝔫 ψ)] (hcop : Nat.Coprime (ratDirichletChar 𝔫 ψ).conductor (kernelUnramRad 𝔫 ψ)) :
    ∑ u : ZMod (kernelModulus 𝔫 ψ), kernelLevelWeight 𝔫 ψ (u.val : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / (kernelModulus 𝔫 ψ : ℂ))) =
      starRingEnd ℂ ((ratDirichletChar 𝔫 ψ).primitiveCharacter
        (kernelUnramRad 𝔫 ψ : ZMod (ratDirichletChar 𝔫 ψ).conductor)) *
      gaussSum ((ratDirichletChar 𝔫 ψ).primitiveCharacter)⁻¹
        (ZMod.stdAddChar.mulShift (n : ZMod (ratDirichletChar 𝔫 ψ).conductor)) *
      (∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if p ∣ n then (0 : ℂ) else (p : ℂ)) := by
  unfold kernelModulus
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f := χ.conductor
  set P₀ := kernelUnramRad 𝔫 ψ; set S := N.primeFactors.filter (fun p ↦ ¬ p ∣ f)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [sum_zmod_mul_crt hcop, ← prod_filter_gaussSum_eq S hS_prime n P₀ rfl]
  have hterm : ∀ (a : ZMod f) (b : ZMod P₀),
      kernelLevelWeight 𝔫 ψ ((((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀)).val : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℂ) * ((((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀)).val : ℂ)) / ((f * P₀ : ℕ) : ℂ))) =
      (starRingEnd ℂ (χ.primitiveCharacter (P₀ : ZMod f)) *
        (χ.primitiveCharacter⁻¹ a * ZMod.stdAddChar.mulShift (n : ZMod f) a)) *
        ((∏ p ∈ S, if (p : ℤ) ∣ (b.val : ℤ) then ((p : ℂ) - 1) else -1) * ZMod.stdAddChar ((n : ZMod P₀) * b)) := by
    intro a b; let u : ZMod (f * P₀) := ((a.val * P₀ + b.val * f : ℕ) : ZMod (f * P₀))
    let u₀ : ℤ := (a.val : ℤ) * P₀ + (b.val : ℤ) * f
    have hu_dvd : ((f * P₀ : ℕ) : ℤ) ∣ (u.val : ℤ) - u₀ := zmod_crt_dvd_sub a b
    have hw : kernelLevelWeight 𝔫 ψ (u.val : ℤ) = starRingEnd ℂ (χ.primitiveCharacter (P₀ : ZMod f)) *
        χ.primitiveCharacter⁻¹ a * ∏ p ∈ S, if (p : ℤ) ∣ (b.val : ℤ) then ((p : ℂ) - 1) else -1 := by
      rw [kernelLevelWeight_congr_f' 𝔫 ψ hu_dvd]; unfold kernelLevelWeight; dsimp only
      have hchar : χ.primitiveCharacter (u₀ : ZMod f) = χ.primitiveCharacter (P₀ : ZMod f) * χ.primitiveCharacter a := by
        rw [show (u₀ : ZMod f) = a * (P₀ : ZMod f) by push_cast [u₀]; simp [ZMod.natCast_self], map_mul, mul_comm]
      have hprod_eq : (∏ p ∈ S, if (p : ℤ) ∣ u₀ then ((p : ℂ) - 1) else -1) =
          ∏ p ∈ S, if (p : ℤ) ∣ (b.val : ℤ) then ((p : ℂ) - 1) else -1 :=
        Finset.prod_congr rfl fun p hp ↦ by
          simp only [prime_dvd_add_mul_iff (hS_prime p hp) (by simp [u₀] : (p : ℤ) ∣ u₀ - u₀)
            (dvd_refl _) (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem id hp))
            (by exact_mod_cast (Finset.mem_filter.mp hp).2 : ¬ (p : ℤ) ∣ (f : ℤ))]
      rw [hchar, map_mul, star_dirichlet_eq_inv χ.primitiveCharacter a, hprod_eq]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / ((f * P₀ : ℕ) : ℂ))) =
        ZMod.stdAddChar.mulShift (n : ZMod f) a * ZMod.stdAddChar ((n : ZMod P₀) * b) := by
      rw [← Int.cast_natCast u.val, exp_zmod_periodic (f * P₀) n hu_dvd,
        show ((u₀ : ℤ) : ℂ) = ((a.val * P₀ + b.val * f : ℕ) : ℂ) by push_cast [u₀]; ring,
        exp_crt_split f P₀ n a b, AddChar.mulShift_apply]
    rw [hw, hexp]; ring
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b).trans ?_
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum]; unfold gaussSum; rfl

private lemma kernelGaussSum_eq_factor {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ)
    [NeZero (Ideal.absNorm 𝔫.1)] [NeZero (ratDirichletChar 𝔫 ψ).conductor] :
    kernelGaussSum d 𝔫 ψ n =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (d : ZMod (Ideal.absNorm 𝔫.1))) *
      (legendreSym d (kernelModulus 𝔫 ψ : ℤ) : ℂ) *
      starRingEnd ℂ ((ratDirichletChar 𝔫 ψ).primitiveCharacter
        (kernelUnramRad 𝔫 ψ : ZMod (ratDirichletChar 𝔫 ψ).conductor)) *
      gaussSum ((ratDirichletChar 𝔫 ψ).primitiveCharacter)⁻¹
        (ZMod.stdAddChar.mulShift (n : ZMod (ratDirichletChar 𝔫 ψ).conductor)) *
      (∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter (fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor),
        if p ∣ n then (0 : ℂ) else (p : ℂ)) *
      gaussSum (quadCharℂ d) (ZMod.stdAddChar.mulShift (n : ZMod d)) := by
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f := χ.conductor
  set P₀ := kernelUnramRad 𝔫 ψ; set f' := kernelModulus 𝔫 ψ
  obtain ⟨hf'N, hf'_ne, _, hcop_f_P₀⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have : NeZero f' := ⟨hf'_ne⟩
  have : NeZero P₀ := ⟨fun h0 ↦ hf'_ne (by rw [show kernelModulus 𝔫 ψ = f * P₀ from rfl, h0, mul_zero])⟩
  have hd_prime : d.Prime := Fact.out
  have hcop_d_N : Nat.Coprime d N := hd_prime.coprime_iff_not_dvd.mpr hdN
  have hcop_f'_d : Nat.Coprime f' d := (hcop_d_N.coprime_dvd_right ⟨kernelCofactor 𝔫 ψ, hf'N.symm⟩).symm
  have : NeZero (f' * d) := ⟨mul_ne_zero hf'_ne hd_prime.ne_zero⟩
  have hrange : kernelGaussSum d 𝔫 ψ n = ∑ s : ZMod (f' * d), kernelLevelWeight 𝔫 ψ (s.val : ℤ) *
      (legendreSym d (s.val : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s.val : ℂ) / ((f' * d : ℕ) : ℂ))) := by
    unfold kernelGaussSum
    exact (Finset.sum_bij (fun (s : ZMod (f' * d)) _ ↦ s.val) (fun s _ ↦ Finset.mem_range.mpr (ZMod.val_lt s))
      (fun s₁ _ s₂ _ h ↦ by rw [← ZMod.natCast_zmod_val s₁, ← ZMod.natCast_zmod_val s₂, h])
      (fun m hm ↦ ⟨(m : ZMod (f' * d)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hrange, sum_zmod_mul_crt hcop_f'_d]
  have hterm : ∀ (u : ZMod f') (c : ZMod d),
      kernelLevelWeight 𝔫 ψ ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℤ)) *
        (legendreSym d ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℤ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((((u.val * d + c.val * f' : ℕ) : ZMod (f' * d)).val : ℂ)) / ((f' * d : ℕ) : ℂ))) =
      ((starRingEnd ℂ (χ (d : ZMod N)) * (legendreSym d (f' : ℤ) : ℂ)) *
        (kernelLevelWeight 𝔫 ψ (u.val : ℤ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / (f' : ℂ))))) *
        (quadCharℂ d c * ZMod.stdAddChar.mulShift (n : ZMod d) c) := by
    intro u c; let s : ZMod (f' * d) := ((u.val * d + c.val * f' : ℕ) : ZMod (f' * d))
    let s₀ : ℤ := (u.val : ℤ) * d + (c.val : ℤ) * f'
    have hs_dvd : ((f' * d : ℕ) : ℤ) ∣ (s.val : ℤ) - s₀ := zmod_crt_dvd_sub u c
    have hw : kernelLevelWeight 𝔫 ψ (s.val : ℤ) = starRingEnd ℂ (χ (d : ZMod N)) * kernelLevelWeight 𝔫 ψ (u.val : ℤ) := by
      rw [kernelLevelWeight_congr_f' 𝔫 ψ (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right f' d)) hs_dvd)]
      have hc : (f' : ℤ) ∣ s₀ - (d : ℤ) * (u.val : ℤ) := ⟨(c.val : ℤ), by dsimp [s₀]; ring⟩
      simpa using kernelLevelWeight_congr_mul 𝔫 ψ (Nat.isCoprime_iff_coprime.mpr hcop_d_N) hc
    have hleg : (legendreSym d (s.val : ℤ) : ℂ) = (legendreSym d (f' : ℤ) : ℂ) * quadCharℂ d c := by
      have hsd : (s.val : ZMod d) = (c.val * f' : ZMod d) := by
        have hdvd : (d : ℤ) ∣ s₀ - (s.val : ℤ) := dvd_sub_comm.mp (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left d f')) hs_dvd)
        simpa [s₀, ZMod.natCast_self] using (ZMod.intCast_eq_intCast_iff_dvd_sub (s.val : ℤ) s₀ d).mpr hdvd
      have h1 : legendreSym d (s.val : ℤ) = legendreSym d ((c.val : ℤ) * (f' : ℤ)) := by
        simp only [legendreSym, Int.cast_natCast, Int.cast_mul]; congr 1
      rw [h1, legendreSym.mul, mul_comm (legendreSym d (c.val : ℤ))]; push_cast; simp [quadCharℂ, legendreSym]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s.val : ℂ) / ((f' * d : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (u.val : ℂ) / (f' : ℂ))) * ZMod.stdAddChar.mulShift (n : ZMod d) c := by
      rw [← Int.cast_natCast s.val, exp_zmod_periodic (f' * d) n hs_dvd,
        show ((s₀ : ℤ) : ℂ) = ((u.val * d + c.val * f' : ℕ) : ℂ) by push_cast [s₀]; ring,
        exp_crt_split f' d n u c, stdAddChar_nat_mul_eq_exp, AddChar.mulShift_apply]
    rw [hw, hleg, hexp]; ring
  refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ hterm u c).trans ?_
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, kernelGaussSum_u_factor 𝔫 ψ n hcop_f_P₀]; unfold gaussSum; ring

/-- Exact Gauss-sum identity for the `a = 0` Lipschitz sum: `G_tot(n) = G_tot(1) · ε(n)` for all
`n : ℕ`. -/
theorem kernelGaussSum_eq_mul_bcChar {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) :
    kernelGaussSum d 𝔫 ψ n = kernelGaussSum d 𝔫 ψ 1 * kernelBCChar d 𝔫 ψ n := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  have : NeZero (ratDirichletChar 𝔫 ψ).conductor := ⟨DirichletCharacter.conductor_ne_zero _⟩
  rw [kernelGaussSum_eq_factor 𝔫 hdN ψ n, kernelGaussSum_eq_factor 𝔫 hdN ψ 1]
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f := χ.conductor
  set S := N.primeFactors.filter (fun p ↦ ¬ p ∣ f)
  have hA : gaussSum χ.primitiveCharacter⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod f)) =
      χ.primitiveCharacter (n : ZMod f) * gaussSum χ.primitiveCharacter⁻¹ (ZMod.stdAddChar.mulShift ((1 : ℕ) : ZMod f)) := by
    rw [Nat.cast_one, AddChar.mulShift_one]
    simpa only [inv_inv] using gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := f)) χ.primitiveCharacter_isPrimitive.inv (n : ZMod f)
  have hB : (∏ p ∈ S, if p ∣ n then (0 : ℂ) else (p : ℂ)) =
      (∏ p ∈ S, if p ∣ n then (0 : ℂ) else 1) * (∏ p ∈ S, if p ∣ (1 : ℕ) then (0 : ℂ) else (p : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).not_dvd_one]
  have hD : gaussSum (quadCharℂ d) (ZMod.stdAddChar.mulShift (n : ZMod d)) =
      (legendreSym d (n : ℤ) : ℂ) * gaussSum (quadCharℂ d) (ZMod.stdAddChar.mulShift ((1 : ℕ) : ZMod d)) := by
    rw [Nat.cast_one, AddChar.mulShift_one]; exact gaussSum_quadCharℂ_mulShift hd8 n
  have hχ_eq : χ.primitiveCharacter (n : ZMod f) * (∏ p ∈ S, if p ∣ n then (0 : ℂ) else 1) = χ (n : ZMod N) := by
    by_cases hcop : Nat.Coprime n N
    · have hprod1 : (∏ p ∈ S, if p ∣ n then (0 : ℂ) else (1 : ℂ)) = 1 := Finset.prod_eq_one fun p hp ↦ by
        simp [show ¬ p ∣ n from fun hpn ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).not_dvd_one
          (hcop ▸ Nat.dvd_gcd hpn (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))]
      rw [hprod1, mul_one]; exact_mod_cast DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.mpr hcop)
    · rw [show χ (n : ZMod N) = 0 from by exact_mod_cast (DirichletCharacter.apply_eq_zero_iff χ n).mpr (by rwa [Nat.isCoprime_iff_coprime])]
      obtain ⟨p, hp_prime, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hcop
      have hpn : p ∣ n := hp_dvd_gcd.trans (Nat.gcd_dvd_left n N)
      by_cases hpf : p ∣ f
      · have hnot : ¬ IsCoprime (n : ℤ) (f : ℤ) := by rw [Nat.isCoprime_iff_coprime]; exact fun hc ↦ hp_prime.not_dvd_one (hc ▸ Nat.dvd_gcd hpn hpf)
        rw [show χ.primitiveCharacter (n : ZMod f) = 0 from by exact_mod_cast (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter n).mpr hnot, zero_mul]
      · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_gcd.trans (Nat.gcd_dvd_right n N), absNorm_ne_zero_of_mem 𝔫⟩, hpf⟩
        rw [Finset.prod_eq_zero hpS (by simp [hpn]), mul_zero]
  rw [hA, hB, hD]; unfold kernelBCChar; rw [← hχ_eq]; ring

/-- Unconditional nonvanishing `G_tot(1) ≠ 0` (yielding `C₁ ≠ 0` in the global theta lift). -/
theorem kernelGaussSum_one_ne_zero {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    kernelGaussSum d 𝔫 ψ 1 ≠ 0 := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  have : NeZero (ratDirichletChar 𝔫 ψ).conductor := ⟨DirichletCharacter.conductor_ne_zero _⟩
  rw [kernelGaussSum_eq_factor 𝔫 hdN ψ 1]
  set N := Ideal.absNorm 𝔫.1; set χ := ratDirichletChar 𝔫 ψ; set f := χ.conductor
  set P₀ := kernelUnramRad 𝔫 ψ; set f' := kernelModulus 𝔫 ψ
  set S := N.primeFactors.filter (fun p ↦ ¬ p ∣ f)
  obtain ⟨hf'N, _, _, hcop_f_P₀⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hd_prime : d.Prime := Fact.out
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
  · rw [ne_eq, map_eq_zero]; exact_mod_cast (DirichletCharacter.apply_ne_zero_iff χ d).mpr
      (Nat.isCoprime_iff_coprime.mpr (hd_prime.coprime_iff_not_dvd.mpr hdN))
  · rw [ne_eq, Int.cast_eq_zero, legendreSym.eq_zero_iff]
    exact fun h0 ↦ hdN (((ZMod.natCast_eq_zero_iff f' d).mp (by exact_mod_cast h0)).trans ⟨kernelCofactor 𝔫 ψ, hf'N.symm⟩)
  · rw [ne_eq, map_eq_zero]; exact_mod_cast (DirichletCharacter.apply_ne_zero_iff χ.primitiveCharacter P₀).mpr
      (Nat.isCoprime_iff_coprime.mpr hcop_f_P₀.symm)
  · rw [Nat.cast_one, AddChar.mulShift_one]; intro h0
    have hnorm := DirichletCharacter.norm_gaussSum_stdAddChar χ.primitiveCharacter_isPrimitive.inv
    rw [h0, norm_zero] at hnorm
    linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne f)) : (0 : ℝ) < f)]
  · exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      simp [hp_prime.not_dvd_one, hp_prime.ne_zero]
  · rw [Nat.cast_one, AddChar.mulShift_one]
    exact gaussSum_ne_zero_of_nontrivial (by simpa using hd_prime.ne_zero) (quadCharℂ_ne_one hd8) (ZMod.isPrimitive_stdAddChar d)

end Lib.HilbertGalois.Rational
