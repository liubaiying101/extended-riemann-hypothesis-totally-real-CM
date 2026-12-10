module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP03Aux
import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP02
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma projNeat_localCongruence (v₀ : New.FinPlace F) {m : ℕ} (hm : quatNeatDepth v₀ ≤ m)
    {A : GL (Fin 2) (New.LocField v₀)} (hA : A ∈ New.localCongruence (Fin 2) v₀ m)
    {N : ℕ} (hN : 0 < N) {c₀ : New.LocField v₀}
    (hpow : (A.val : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) ^ N = Matrix.scalar (Fin 2) c₀) :
    ∃ z : New.LocField v₀, A.val = Matrix.scalar (Fin 2) z := by
  let K := New.LocField v₀
  obtain ⟨p, k_q, -, hp_mem, hp_prime, hq_eq⟩ := v₀.asIdeal.exists_prime_and_absNorm_eq_pow
  have hq_mem : (v₀.q : 𝓞 F) ∈ v₀.asIdeal := Ideal.absNorm_mem v₀.asIdeal
  have hq_ne : (v₀.q : K) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
  have hq_lt : Valued.v (v₀.q : K) < 1 := by
    rw [show (v₀.q : K) = algebraMap F K (v₀.q : 𝓞 F) by simp, New.v_algebraMap_eq_intValuation]
    exact (v₀.intValuation_lt_one_iff_mem _).mpr hq_mem
  let e_q : ℕ := (-(WithZero.log (Valued.v (v₀.q : K)))).toNat
  have hlog_neg : WithZero.log (Valued.v (v₀.q : K)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log (Valued.v.ne_zero_iff.mpr hq_ne), WithZero.exp_zero]
    exact hq_lt
  have heq_val : Valued.v (v₀.q : K) = WithZero.exp (-(e_q : ℤ)) := by
    have : -(e_q : ℤ) = WithZero.log (Valued.v (v₀.q : K)) := by dsimp [e_q]; omega
    rw [this, WithZero.exp_log (Valued.v.ne_zero_iff.mpr hq_ne)]
  have hp_ge : WithZero.exp (-(e_q : ℤ)) ≤ Valued.v (p : K) := by
    rw [← heq_val]
    have hk_q_ne : k_q ≠ 0 := fun h0 ↦ by
      have : v₀.q = 1 := by change v₀.asIdeal.absNorm = 1; rw [hq_eq, h0, pow_zero]
      exact v₀.one_lt_q.ne' this
    have hp_dvd : p ∣ v₀.q := by change p ∣ v₀.asIdeal.absNorm; rw [hq_eq]; exact dvd_pow_self p hk_q_ne
    obtain ⟨q', hq'⟩ := hp_dvd
    have hq'_le : Valued.v (q' : K) ≤ 1 := by
      simpa using New.mem_LocInt.mp ((q' : ℕ) : New.LocInt v₀).property
    calc Valued.v (v₀.q : K) = Valued.v (p : K) * Valued.v (q' : K) := by
          rw [hq', Nat.cast_mul, map_mul]
      _ ≤ Valued.v (p : K) * 1 := mul_le_mul_of_nonneg_left hq'_le zero_le
      _ = Valued.v (p : K) := mul_one _
  have h2_ge : WithZero.exp (-(e_q : ℤ)) ≤ Valued.v (2 : K) := by
    by_cases hp2 : p = 2
    · rw [hp2] at hp_ge; exact hp_ge
    · have h2_not : (2 : 𝓞 F) ∉ v₀.asIdeal := by
        intro h2m
        have hcop : IsCoprime (p : 𝓞 F) 2 :=
          (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)).cast
        obtain ⟨a, b, hab⟩ := hcop
        have h1 : (1 : 𝓞 F) ∈ v₀.asIdeal :=
          hab ▸ add_mem (Ideal.mul_mem_left _ a hp_mem) (Ideal.mul_mem_left _ b h2m)
        exact v₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      have hv2 : Valued.v (2 : K) = 1 := by
        have h := New.v_algebraMap_eq_one h2_not
        have h2int : ((2 : 𝓞 F) : F) = (2 : F) := by
          change algebraMap (𝓞 F) F 2 = 2; exact map_ofNat _ 2
        rwa [h2int, map_ofNat] at h
      rw [hv2, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  let E : Matrix (Fin 2) (Fin 2) K := A.val - 1
  have hE : ∀ i j, Valued.v (E i j) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
    (New.mem_localCongruence.mp hA).2
  have hm_bd : 2 * e_q + 2 ≤ m := hm
  let tr : K := A.val.trace
  let det : K := A.val.det
  let Δ : K := tr ^ 2 - 4 * det
  let D₀ : Matrix (Fin 2) (Fin 2) K := A.val - (tr / 2) • 1
  have hD₀_sq : D₀ ^ 2 = (Δ / 4) • 1 := by
    ext i j
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · dsimp only [D₀, Δ, tr, det]
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
        Matrix.one_apply_ne Fin.zero_ne_one.symm, Matrix.trace_fin_two, Matrix.det_fin_two,
        smul_eq_mul]
      ring_nf
  have hD₀_tr : D₀.trace = 0 := by
    dsimp only [D₀, tr]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have htr_eq : tr = 2 + (E 0 0 + E 1 1) := by
    have hAE : A.val = 1 + E := (add_sub_cancel 1 A.val).symm
    dsimp only [tr]
    rw [hAE]
    simp only [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_fin_two]
    ring
  have hv_tr : Valued.v tr = Valued.v (2 : K) := by
    have hlt : Valued.v (E 0 0 + E 1 1) < Valued.v (2 : K) := by
      have h1 : Valued.v (E 0 0 + E 1 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
        (Valuation.map_add_le_max' _ _ _).trans (max_le (hE 0 0) (hE 1 1))
      have h2 : WithZero.exp (-((m + 1 : ℕ) : ℤ)) < WithZero.exp (-(e_q : ℤ)) :=
        WithZero.exp_lt_exp.mpr (by omega)
      exact (h1.trans_lt h2).trans_le h2_ge
    rw [htr_eq]
    exact Valuation.map_add_eq_of_lt_left _ hlt
  have htr_ne : tr ≠ 0 := by
    have h2_ne : (2 : K) ≠ 0 := two_ne_zero
    intro h0
    rw [h0, map_zero] at hv_tr
    exact h2_ne (Valued.v.zero_iff.mp hv_tr.symm)
  have hA_eq : A.val = (tr / 2) • 1 + D₀ := by dsimp only [D₀]; simp
  have hscal_eq (z : K) : Matrix.scalar (Fin 2) z = z • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  by_cases hΔ : Δ = 0
  · have hD₀2 : D₀ ^ 2 = 0 := by rw [hD₀_sq, hΔ, zero_div, zero_smul]
    have hpow_D₀ (n : ℕ) : A.val ^ n = (tr / 2) ^ n • 1 + ((n : K) * (tr / 2) ^ (n - 1)) • D₀ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, hA_eq, add_mul, mul_add, mul_add]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
          ← sq D₀, hD₀2, smul_zero, add_zero]
        rw [← pow_succ']
        rcases n with _ | n
        · simp
        · simp only [Nat.add_one_sub_one, add_assoc, ← add_smul, Nat.cast_add, Nat.cast_one]
          rw [show n + (1 + 1) - 1 = n + 1 by omega]
          congr 1; rw [pow_succ]; ring_nf
    have heq : (tr / 2) ^ N • 1 + ((N : K) * (tr / 2) ^ (N - 1)) • D₀ = c₀ • 1 := by
      rw [← hpow_D₀ N, hpow, hscal_eq]
    have hD₀_eq : ((N : K) * (tr / 2) ^ (N - 1)) • D₀ = (c₀ - (tr / 2) ^ N) • 1 := by
      rw [sub_smul]; exact eq_sub_of_add_eq' heq
    have htr_0 : (0 : K) = 2 * (c₀ - (tr / 2) ^ N) := by
      have h1 := congrArg Matrix.trace hD₀_eq
      simpa [Matrix.trace_smul, hD₀_tr, Matrix.trace_one] using h1
    have hc_eq : c₀ = (tr / 2) ^ N := by
      have : c₀ - (tr / 2) ^ N = 0 := (mul_eq_zero.mp htr_0.symm).resolve_left two_ne_zero
      exact sub_eq_zero.mp this
    rw [hc_eq, sub_self, zero_smul] at hD₀_eq
    have hcoef : (N : K) * (tr / 2) ^ (N - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ (div_ne_zero htr_ne two_ne_zero))
    have hD₀_0 : D₀ = 0 := by
      have h1 := congrArg (fun M ↦ ((N : K) * (tr / 2) ^ (N - 1))⁻¹ • M) hD₀_eq
      rw [smul_smul, inv_mul_cancel₀ hcoef, one_smul, smul_zero] at h1
      exact h1
    refine ⟨tr / 2, ?_⟩
    rw [hA_eq, hD₀_0, add_zero, hscal_eq]
  · exfalso
    have hΔ_eq : Δ = (E 0 0 - E 1 1) ^ 2 + 4 * E 0 1 * E 1 0 := by
      have hAE : A.val = 1 + E := (add_sub_cancel 1 A.val).symm
      dsimp only [Δ, tr, det]
      rw [hAE]
      simp only [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    have hv_Δ : Valued.v Δ ≤ WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) := by
      have h4 : Valued.v (4 : K) ≤ 1 := by
        simpa using v_natCast_le_one v₀ 4
      have ht1 : Valued.v ((E 0 0 - E 1 1) ^ 2) ≤ WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) := by
        have hsub : Valued.v (E 0 0 - E 1 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg]
          exact (Valuation.map_add_le_max' _ _ _).trans (max_le (hE 0 0) (by simpa using hE 1 1))
        rw [map_pow, sq, show -2 * ((m + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) by ring,
          WithZero.exp_add]
        exact mul_le_mul' hsub hsub
      have ht2 : Valued.v (4 * E 0 1 * E 1 0) ≤ WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) := by
        rw [map_mul, map_mul, show -2 * ((m + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) by ring,
          WithZero.exp_add]
        exact mul_le_mul' (mul_le_of_le_one_left' h4 |>.trans (hE 0 1)) (hE 1 0)
      rw [hΔ_eq]
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le ht1 ht2)
    let d : K := Δ / tr ^ 2
    have hd_ne : d ≠ 0 := div_ne_zero hΔ (pow_ne_zero 2 htr_ne)
    have hv_d : Valued.v d ≤ WithZero.exp (-(2 * e_q + 6 : ℤ)) := by
      rw [map_div₀, map_pow, hv_tr]
      have htr2 : WithZero.exp (-2 * (e_q : ℤ)) ≤ Valued.v (2 : K) ^ 2 := by
        rw [sq, show (-2 * (e_q : ℤ)) = -(e_q : ℤ) + -(e_q : ℤ) by ring, WithZero.exp_add]
        exact mul_le_mul' h2_ge h2_ge
      have hdiv := div_le_div₀ zero_le hv_Δ WithZero.exp_pos htr2
      refine hdiv.trans ?_
      rw [← WithZero.exp_sub, WithZero.exp_le_exp]
      omega
    have hd_lt_p : Valued.v d < Valued.v (p : K) :=
      (hv_d.trans_lt (WithZero.exp_lt_exp.mpr (by omega))).trans_le hp_ge
    have hd_lt_2 : Valued.v d < Valued.v (2 : K) :=
      (hv_d.trans_lt (WithZero.exp_lt_exp.mpr (by omega))).trans_le h2_ge
    have hd_lt_1 : Valued.v d < 1 := hv_d.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    let ω₀ : QuadraticAlgebra K d 0 := QuadraticAlgebra.omega
    have hD2 : ((2 / tr) • D₀) * ((2 / tr) • D₀) = d • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [smul_mul_smul, ← sq D₀, hD₀_sq, smul_smul]
      congr 1; dsimp only [d]; field_simp [htr_ne]; ring
    let Φ : QuadraticAlgebra K d 0 →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
      QuadraticAlgebra.lift ⟨(2 / tr) • D₀, by rw [hD2, zero_smul, add_zero]⟩
    have hΦ_inj : Function.Injective Φ := fun x y h ↦ by
      have hsub : Φ (x - y) = 0 := by rw [map_sub, h, sub_self]
      have htr0 : 2 * (x - y).re = 0 := by
        have h1 := congrArg Matrix.trace hsub
        simpa [Φ, Matrix.trace_add, Matrix.trace_smul, hD₀_tr, Matrix.trace_one] using h1
      have hre0 : (x - y).re = 0 := (mul_eq_zero.mp htr0).resolve_left two_ne_zero
      have him_mat : (x - y).im • ((2 / tr) • D₀) = 0 := by
        simpa [Φ, hre0] using hsub
      have hsq : ((x - y).im * d) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
        have h1 := congrArg (· * ((2 / tr) • D₀)) him_mat
        rw [Algebra.smul_mul_assoc, hD2, smul_smul, zero_mul] at h1
        exact h1
      have him0 : (x - y).im = 0 :=
        (mul_eq_zero.mp (by simpa using congrFun (congrFun hsq 0) 0)).resolve_right hd_ne
      exact sub_eq_zero.mp (QuadraticAlgebra.ext hre0 him0)
    have hc₀_ne : c₀ ≠ 0 := by
      have hdet_pow : det ^ N = c₀ ^ 2 := by
        have h1 := congrArg Matrix.det hpow
        rw [Matrix.det_pow, hscal_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
        exact h1
      intro h0
      rw [h0, zero_pow two_ne_zero] at hdet_pow
      exact A.det.ne_zero (eq_zero_of_pow_eq_zero hdet_pow)
    have hΦ_plus : Φ (1 + ω₀) = (2 / tr) • A.val := by
      change (1 + ω₀).re • 1 + (1 + ω₀).im • ((2 / tr) • D₀) = (2 / tr) • A.val
      simp only [ω₀, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        add_zero, zero_add, one_smul]
      rw [hA_eq, smul_add, smul_smul, show (2 / tr) * (tr / 2) = 1 by field_simp [htr_ne]]
      simp only [one_smul]
    have hΦ_minus : Φ (1 - ω₀) = (2 / tr) • ((tr / 2) • 1 - D₀) := by
      change (1 - ω₀).re • 1 + (1 - ω₀).im • ((2 / tr) • D₀) = (2 / tr) • ((tr / 2) • 1 - D₀)
      dsimp only [D₀]
      simp only [ω₀, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        sub_zero, zero_sub, one_smul, neg_one_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> (simp only [hij, ↓reduceIte]; field_simp [htr_ne]; ring_nf)
    have hprod_det : A.val * ((tr / 2) • 1 - D₀) = det • 1 := by
      have hsub : (tr / 2) • 1 - D₀ = tr • 1 - A.val := by
        dsimp only [D₀]; ext i j; simp; ring_nf
      rw [hsub]
      ext i j
      revert i j
      rw [Fin.forall_fin_two]
      refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      · dsimp only [tr, det]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, Matrix.trace_fin_two, Matrix.det_fin_two,
          smul_eq_mul]
        ring_nf
    have hcomm_det : Commute A.val ((tr / 2) • 1 - D₀) := by
      have hsub : (tr / 2) • 1 - D₀ = tr • 1 - A.val := by
        dsimp only [D₀]; ext i j; simp; ring_nf
      rw [hsub]
      exact ((Commute.one_right A.val).smul_right tr).sub_right (Commute.refl A.val)
    have hminus_pow : ((tr / 2) • 1 - D₀) ^ N = c₀ • 1 := by
      have h1 : A.val ^ N * ((tr / 2) • 1 - D₀) ^ N = (det ^ N) • 1 := by
        rw [← hcomm_det.mul_pow, hprod_det, smul_pow, one_pow]
      rw [hpow, hscal_eq, smul_mul_assoc, one_mul] at h1
      have hdet_pow : det ^ N = c₀ ^ 2 := by
        have h2 := congrArg Matrix.det hpow
        rw [Matrix.det_pow, hscal_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h2
        exact h2
      rw [hdet_pow, sq] at h1
      have h2 := congrArg (c₀⁻¹ • ·) h1
      simpa [smul_smul, hc₀_ne] using h2
    have hpow_eq : (1 + ω₀) ^ N = (1 - ω₀) ^ N := hΦ_inj <| by
      rw [map_pow, map_pow, hΦ_plus, hΦ_minus, smul_pow, smul_pow, hpow, hscal_eq, hminus_pow]
    exact projNeat_quadAlg_contra v₀ hp_mem hp_prime hd_lt_p hd_lt_2 hd_lt_1 hN hpow_eq

end Lib.HilbertGalois.QCT
