module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Order-bounding and archimedean helpers for `quatEllStabCard = 1`

Extracted from `SupercuspidalJLTransferNeatOrb` to respect the 400-LOC limit:
`v_prime_gt_exp_neatDepth`, `realEmb_nrd_nonneg_of_ram`, `div_ring_nrd_ne_zero`,
`one_sub_mul_sum_desc`, `quat_pow_eq_one_of_norm_one_trd_le_two`, and
`trd_sq_le_four_of_comm_elliptic`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma v_prime_gt_exp_neatDepth (v₀ : New.FinPlace F) {m : ℕ} (hm : quatNeatDepth v₀ ≤ m)
    {p : ℕ} (hp : Nat.Prime p) :
    WithZero.exp (-((m + 1 : ℕ) : ℤ)) < Valued.v (p : New.LocField v₀) := by
  let K := New.LocField v₀
  obtain ⟨p_q, k_q, -, hp_mem, hpq_prime, hq_eq⟩ := v₀.asIdeal.exists_prime_and_absNorm_eq_pow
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
  have hpq_ge : WithZero.exp (-(e_q : ℤ)) ≤ Valued.v (p_q : K) := by
    rw [← heq_val]
    have hk_q_ne : k_q ≠ 0 := fun h0 ↦ v₀.one_lt_q.ne' (by change v₀.asIdeal.absNorm = 1; rw [hq_eq, h0, pow_zero])
    obtain ⟨q', hq'⟩ : p_q ∣ v₀.q := by change p_q ∣ v₀.asIdeal.absNorm; rw [hq_eq]; exact dvd_pow_self p_q hk_q_ne
    have hq'_le : Valued.v (q' : K) ≤ 1 := New.mem_LocInt.mp ((q' : ℕ) : New.LocInt v₀).property
    calc Valued.v (v₀.q : K) = Valued.v (p_q : K) * Valued.v (q' : K) := by rw [hq', Nat.cast_mul, map_mul]
      _ ≤ Valued.v (p_q : K) * 1 := mul_le_mul_of_nonneg_left hq'_le zero_le
      _ = Valued.v (p_q : K) := mul_one _
  have hm_bd : 2 * e_q + 2 ≤ m := hm
  by_cases hpeq : p = p_q
  · rw [hpeq]; exact (WithZero.exp_lt_exp.mpr (by omega)).trans_le hpq_ge
  · have hp_not : (p : 𝓞 F) ∉ v₀.asIdeal := fun hpm ↦ by
      obtain ⟨a, b, hab⟩ := (hpq_prime.coprime_iff_not_dvd.mpr fun hd ↦ hpeq ((Nat.prime_dvd_prime_iff_eq hpq_prime hp).mp hd).symm).cast (R := 𝓞 F)
      exact v₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ add_mem (Ideal.mul_mem_left _ a hp_mem) (Ideal.mul_mem_left _ b hpm)))
    have hvp : Valued.v (p : K) = 1 := by
      have h := New.v_algebraMap_eq_one hp_not
      rwa [show ((p : 𝓞 F) : F) = (p : F) from map_natCast _ p, map_natCast] at h
    rw [hvp, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

lemma realEmb_nrd_nonneg_of_ram {D : QuatAlg F} {τ : InfinitePlace F}
    (hram : ¬ D.IsSplitAtInfPlace τ) (x : D.Carrier) :
    0 ≤ realEmb τ (D.nrd x) ∧ (realEmb τ (D.nrd x) = 0 → x = 0) := by
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hram
  have ha' : 0 < -realEmb τ D.a := neg_pos.mpr (lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha))
  have hb' : 0 < -realEmb τ D.b := neg_pos.mpr (lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb))
  have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg (neg_pos.mp ha') (neg_pos.mp hb')
  have hre : realEmb τ (D.nrd x) = (realEmb τ x.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 +
      (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  have t0 := sq_nonneg (realEmb τ x.re); have t1 := mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI))
  have t2 := mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)); have t3 := mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))
  refine ⟨by rw [hre]; positivity, fun h0 ↦ ?_⟩
  rw [hre] at h0; ext <;> apply (realEmb τ).injective <;> simp only [QuaternionAlgebra.re_zero,
    QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero] <;>
    [exact sq_eq_zero_iff.mp (by linarith);
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha'.ne');
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb'.ne');
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hab'.ne')]

lemma div_ring_nrd_ne_zero (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hF : 2 ≤ Module.finrank ℚ F)
    {x : D.Carrier} (hx : x ≠ 0) : D.nrd x ≠ 0 := by
  have hcard : 1 < Fintype.card (InfinitePlace F) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, ← IsTotallyReal.finrank]
    exact hF
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card hcard τ₀
  exact fun h0 ↦ hx ((realEmb_nrd_nonneg_of_ram (hcurve.2 τ hτ) x).2 (by rw [h0, map_zero]))

lemma one_sub_mul_sum_desc (R : Type*) [Ring R] (x : R) : ∀ p : ℕ,
    (1 - x) * ∑ k ∈ Finset.range p, (p - 1 - k : ℕ) • x ^ k =
      (p : R) - ∑ k ∈ Finset.range p, x ^ k
  | 0 => by simp
  | p + 1 => by
    have hgeom : (1 - x) * ∑ k ∈ Finset.range p, x ^ k = 1 - x ^ p := by
      induction p with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring
    have hsplit : ∑ k ∈ Finset.range (p + 1), ((p + 1) - 1 - k : ℕ) • x ^ k =
        (∑ k ∈ Finset.range p, (p - 1 - k : ℕ) • x ^ k) + ∑ k ∈ Finset.range p, x ^ k := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, zero_smul, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < p := Finset.mem_range.mp hk
      rw [show p - k = (p - 1 - k) + 1 by omega, add_nsmul, one_smul]
    rw [hsplit, mul_add, one_sub_mul_sum_desc R x p, hgeom, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    abel

private def quatPowCoeff {F : Type} [Field F] (r : F) : ℕ → F × F
  | 0 => (0, 1)
  | n + 1 => (r * (quatPowCoeff r n).1 + (quatPowCoeff r n).2, -(quatPowCoeff r n).1)

lemma quat_pow_eq_one_of_norm_one_trd_le_two (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hF : 2 ≤ Module.finrank ℚ F)
    (u : D.Carrierˣ) (hnrd : D.nrd u.1 = 1)
    (hbd : ∀ k : ℕ, IsIntegral ℤ (D.trd (u.1 ^ k)) ∧
      ∀ τ : InfinitePlace F, |realEmb τ (D.trd (u.1 ^ k))| ≤ 2) :
    ∃ N : ℕ, 0 < N ∧ u ^ N = 1 := by
  let r : F := D.trd u.1
  have hch : u.1 ^ 2 = algebraMap F D.Carrier r * u.1 - 1 := by
    rw [sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hn : u.1.re ^ 2 - D.a * u.1.imI ^ 2 - D.b * u.1.imJ ^ 2 + D.a * D.b * u.1.imK ^ 2 = 1 := by
      have h := hnrd
      simp [QuatAlg.nrd, quatNrd] at h
      linear_combination h
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul, r,
      QuatAlg.trd, quatTrd, LinearMap.coe_mk, AddHom.coe_mk]
    · linear_combination -hn
    all_goals ring
  let ab := quatPowCoeff r
  have hpow_rec {A : Type} [Ring A] [Algebra F A] (x : A) (hx : x ^ 2 = algebraMap F A r * x - 1) :
      ∀ n : ℕ, x ^ n = algebraMap F A (ab n).1 * x + algebraMap F A (ab n).2 := by
    intro n; induction n with
    | zero => simp [ab, quatPowCoeff]
    | succ n ih =>
      rw [pow_succ, ih, add_mul, mul_assoc, ← sq, hx]
      simp only [ab, quatPowCoeff, mul_sub, mul_one, map_add, map_neg, add_mul]
      rw [← mul_assoc, ← map_mul, mul_comm (quatPowCoeff r n).1 r]
      abel
  have htrd_u (n : ℕ) : D.trd (u.1 ^ n) = (ab n).1 * r + 2 * (ab n).2 := by
    rw [hpow_rec u.1 hch n]
    simp [r, QuatAlg.trd, quatTrd, Algebra.algebraMap_eq_smul_one]; ring
  let c : ℝ := realEmb τ₀ r / 2
  have hc : |c| ≤ 1 := by
    have := (hbd 1).2 τ₀; rw [pow_one] at this
    dsimp [c, r]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hc, abs_nonneg c]
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  let ζ : ℂ := ⟨c, s⟩
  have hζ_norm : ζ * star ζ = 1 := by
    apply Complex.ext <;> simp [ζ, s, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - c ^ 2)] <;> ring
  have hζ_inv : ζ⁻¹ = star ζ := (eq_inv_of_mul_eq_one_right hζ_norm).symm
  have hζ_sum : ζ + ζ⁻¹ = (realEmb τ₀ r : ℂ) := by
    rw [hζ_inv]; apply Complex.ext <;> simp [ζ, c]
  have hζ_sq : ζ ^ 2 = (realEmb τ₀ r : ℂ) * ζ - 1 := by
    have h1 : ζ * (ζ + ζ⁻¹) = ζ * (realEmb τ₀ r : ℂ) := congrArg (ζ * ·) hζ_sum
    rw [mul_add, mul_inv_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hζ_norm; exact zero_ne_one hζ_norm),
      ← sq, mul_comm ζ _] at h1
    exact eq_sub_of_add_eq h1
  have hζ_inv_sq : (ζ⁻¹) ^ 2 = (realEmb τ₀ r : ℂ) * ζ⁻¹ - 1 := by
    have h1 : ζ⁻¹ * (ζ + ζ⁻¹) = ζ⁻¹ * (realEmb τ₀ r : ℂ) := congrArg (ζ⁻¹ * ·) hζ_sum
    rw [mul_add, inv_mul_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hζ_norm; exact zero_ne_one hζ_norm),
      ← sq, mul_comm ζ⁻¹ _, add_comm] at h1
    exact eq_sub_of_add_eq h1
  have hEmb (x : F) : (@algebraMap F ℂ _ _ τ₀.embedding.toAlgebra x) = (realEmb τ₀ x : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₀) x).symm
  have hζ_rec (n : ℕ) : ζ ^ n = (realEmb τ₀ (ab n).1 : ℂ) * ζ + (realEmb τ₀ (ab n).2 : ℂ) := by
    simpa [hEmb] using
      @hpow_rec ℂ inferInstance τ₀.embedding.toAlgebra ζ (by simpa [hEmb] using hζ_sq) n
  have hζ_inv_rec (n : ℕ) : (ζ⁻¹) ^ n = (realEmb τ₀ (ab n).1 : ℂ) * ζ⁻¹ + (realEmb τ₀ (ab n).2 : ℂ) := by
    simpa [hEmb] using
      @hpow_rec ℂ inferInstance τ₀.embedding.toAlgebra ζ⁻¹ (by simpa [hEmb] using hζ_inv_sq) n
  have hfin_set : {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 2}.Finite :=
    Embeddings.finite_of_norm_le F ℂ 2
  have htrd_in (n : ℕ) : D.trd (u.1 ^ n) ∈ {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 2} :=
    ⟨(hbd n).1, fun φ ↦ by
      have h2 := (hbd n).2 (InfinitePlace.mk φ)
      have h3 : (InfinitePlace.mk φ).embedding (D.trd (u.1 ^ n)) =
          (realEmb (InfinitePlace.mk φ) (D.trd (u.1 ^ n)) : ℂ) :=
        (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal _) _).symm
      rw [← InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ),
        h3, Complex.norm_real]
      exact h2⟩
  obtain ⟨k₁, k₂, hne, htr_eq⟩ := hfin_set.exists_lt_map_eq_of_forall_mem htrd_in
  have hsum_eq : ζ ^ k₁ + ζ⁻¹ ^ k₁ = ζ ^ k₂ + ζ⁻¹ ^ k₂ := by
    have hk (n : ℕ) : ζ ^ n + ζ⁻¹ ^ n = (realEmb τ₀ (D.trd (u.1 ^ n)) : ℂ) := by
      rw [hζ_rec n, hζ_inv_rec n, htrd_u n]
      calc (realEmb τ₀ (ab n).1 : ℂ) * ζ + (realEmb τ₀ (ab n).2 : ℂ) +
            ((realEmb τ₀ (ab n).1 : ℂ) * ζ⁻¹ + (realEmb τ₀ (ab n).2 : ℂ))
          = (realEmb τ₀ (ab n).1 : ℂ) * (ζ + ζ⁻¹) + 2 * (realEmb τ₀ (ab n).2 : ℂ) := by ring
        _ = (realEmb τ₀ ((ab n).1 * r + 2 * (ab n).2) : ℂ) := by
          rw [hζ_sum]
          simp only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
    rw [hk k₁, hk k₂, htr_eq]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hζ_norm; exact zero_ne_one hζ_norm
  have hfac : (ζ ^ (k₂ - k₁) - 1) * (ζ ^ (k₁ + k₂) - 1) = 0 := by
    have hk12 : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_cancel' hne.le
    have hp1 : ζ ^ k₂ * ζ⁻¹ ^ k₂ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow]
    have hp2 : ζ ^ k₂ * ζ⁻¹ ^ k₁ = ζ ^ (k₂ - k₁) := by
      conv_lhs => rw [← hk12, pow_add, mul_assoc, mul_comm (ζ ^ (k₂ - k₁)), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hζ_ne, one_pow, one_mul]
    have hmul : ζ ^ k₂ * (ζ ^ k₂ + ζ⁻¹ ^ k₂ - (ζ ^ k₁ + ζ⁻¹ ^ k₁)) =
        (ζ ^ (k₂ - k₁) - 1) * (ζ ^ (k₁ + k₂) - 1) := by
      rw [mul_sub, mul_add, mul_add, hp1, hp2,
        show ζ ^ k₂ * ζ ^ k₂ = ζ ^ (k₂ - k₁) * ζ ^ (k₁ + k₂) by
          rw [← pow_add, ← pow_add, show k₂ - k₁ + (k₁ + k₂) = k₂ + k₂ by omega],
        show ζ ^ k₂ * ζ ^ k₁ = ζ ^ (k₁ + k₂) by rw [← pow_add, add_comm]]
      ring
    rw [← hmul, hsum_eq, sub_self, mul_zero]
  obtain ⟨N, hN_pos, hζN⟩ : ∃ N : ℕ, 0 < N ∧ ζ ^ N = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨k₂ - k₁, Nat.sub_pos_of_lt hne, sub_eq_zero.mp h⟩
    · exact ⟨k₁ + k₂, by omega, sub_eq_zero.mp h⟩
  by_cases hζ_real : ζ = ζ⁻¹
  · have hsq1 : (u.1 - algebraMap F D.Carrier (r / 2)) ^ 2 = 0 := by
      have hc1 : c ^ 2 = 1 := by
        have him := congrArg Complex.im hζ_real
        rw [hζ_inv] at him; simp only [ζ, Complex.star_def, Complex.conj_im] at him
        have hs0 : s = 0 := by linarith
        have := congrArg (· ^ 2) hs0
        dsimp [s] at this; rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - c ^ 2)] at this
        linarith
      have hr_sq : r ^ 2 = 4 := (realEmb τ₀).injective (by
        have hcr : realEmb τ₀ r = 2 * c := by dsimp [c]; ring
        rw [map_pow, hcr, map_ofNat]; linear_combination 4 * hc1)
      calc (u.1 - algebraMap F D.Carrier (r / 2)) ^ 2
          = u.1 ^ 2 - algebraMap F D.Carrier r * u.1 + algebraMap F D.Carrier (r ^ 2 / 4) := by
            have h2 : algebraMap F D.Carrier (r / 2) * u.1 + algebraMap F D.Carrier (r / 2) * u.1 =
                algebraMap F D.Carrier r * u.1 := by rw [← add_mul, ← map_add, add_halves]
            rw [sq, sub_mul, mul_sub, mul_sub, ← sq, ← Algebra.commutes (r / 2) u.1,
              ← map_mul, show r / 2 * (r / 2) = r ^ 2 / 4 by ring, ← h2]
            abel
        _ = 0 := by rw [hch, hr_sq, div_self (by norm_num : (4 : F) ≠ 0), map_one]; abel
    have hu_eq : u.1 = algebraMap F D.Carrier (r / 2) := by
      by_contra hne_u
      have hn0 := div_ring_nrd_ne_zero D τ₀ hcurve hF (sub_ne_zero.mpr hne_u)
      have hnsq := congrArg D.nrd hsq1
      rw [map_pow, map_zero, sq_eq_zero_iff] at hnsq
      exact hn0 hnsq
    refine ⟨2, by norm_num, Units.ext ?_⟩
    have hr2' : (r / 2) ^ 2 = 1 := by
      have h1 := congrArg D.nrd hu_eq
      rw [hnrd] at h1
      simp only [QuatAlg.nrd, quatNrd] at h1
      have h2 : r / 2 * (r / 2) = 1 := by simpa [Algebra.algebraMap_eq_smul_one] using h1.symm
      rw [sq, h2]
    rw [Units.val_pow_eq_pow_val, hu_eq, ← map_pow, hr2', map_one, Units.val_one]
  · have hζ_invN : (ζ⁻¹) ^ N = 1 := by rw [inv_pow, hζN, inv_one]
    have ha0 : realEmb τ₀ (ab N).1 = 0 := by
      have hsub := sub_eq_zero.mpr ((hζ_rec N).symm.trans (hζN.trans (hζ_invN.symm.trans (hζ_inv_rec N))))
      have hmul : (realEmb τ₀ (ab N).1 : ℂ) * (ζ - ζ⁻¹) = 0 := by linear_combination hsub
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_real))
    have haN : (ab N).1 = 0 := (realEmb τ₀).injective (ha0.trans (map_zero _).symm)
    have hb1 : realEmb τ₀ (ab N).2 = 1 := by
      have h1 := (hζ_rec N).symm.trans hζN
      rw [ha0, Complex.ofReal_zero, zero_mul, zero_add] at h1
      exact_mod_cast h1
    have hbN : (ab N).2 = 1 := (realEmb τ₀).injective (hb1.trans (map_one _).symm)
    refine ⟨N, hN_pos, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hpow_rec u.1 hch N, haN, hbN, map_zero, map_one, zero_mul, zero_add,
      Units.val_one]

lemma trd_abs_le_two_of_comm_elliptic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) {δ : D.Carrierˣ} (hδ : IsIndefElliptic D τ₀ δ)
    {x : D.Carrier} (hnrd : D.nrd x = 1) (hcomm : x * δ.val = δ.val * x) :
    ∀ τ : InfinitePlace F, |realEmb τ (D.trd x)| ≤ 2 := fun τ ↦ by
  have hδ_nc : δ ∉ D.centerUnits := by
    rintro ⟨a, ha⟩
    have he : (realEmb τ₀ (D.trd δ.val)) ^ 2 = 4 * realEmb τ₀ (D.nrd δ.val) := by
      rw [← ha]; simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]
      ring
    exact hδ.ne he
  have hsq_le : (realEmb τ (D.trd x)) ^ 2 ≤ 4 := by
    by_cases hτ : τ = τ₀
    · subst hτ
      let δ₀ := δ.val - δ.val.re • (1 : D.Carrier)
      let x₀ := x - x.re • (1 : D.Carrier)
      have hcm : x₀ * δ₀ = δ₀ * x₀ := by
        simp only [x₀, δ₀, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          one_mul, mul_one, smul_sub, smul_smul, hcomm]
        simp only [mul_comm δ.val.re x.re]; abel
      have hci := congrArg QuaternionAlgebra.imI hcm
      have hcj := congrArg QuaternionAlgebra.imJ hcm
      have hck := congrArg QuaternionAlgebra.imK hcm
      simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hci hcj hck
      rw [show δ₀.re = 0 by simp [δ₀], show x₀.re = 0 by simp [x₀]] at hci hcj hck
      have hij : x₀.imI * δ₀.imJ = x₀.imJ * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination hck : (2 : F) * (x₀.imI * δ₀.imJ - x₀.imJ * δ₀.imI) = 0)).resolve_left two_ne_zero)
      have hik : x₀.imI * δ₀.imK = x₀.imK * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination hcj : (2 : F) * D.a * (x₀.imI * δ₀.imK - x₀.imK * δ₀.imI) = 0)).resolve_left
        (mul_ne_zero two_ne_zero D.ha))
      have hjk : x₀.imJ * δ₀.imK = x₀.imK * δ₀.imJ := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -hci : (2 : F) * D.b * (x₀.imJ * δ₀.imK - x₀.imK * δ₀.imJ) = 0)).resolve_left
        (mul_ne_zero two_ne_zero D.hb))
      have hne : δ₀.imI ≠ 0 ∨ δ₀.imJ ≠ 0 ∨ δ₀.imK ≠ 0 := by
        by_contra! hall
        exact hδ_nc ⟨Units.mk0 δ.val.re (fun h0 ↦ δ.ne_zero (QuaternionAlgebra.ext h0
          (by simpa [δ₀] using hall.1) (by simpa [δ₀] using hall.2.1) (by simpa [δ₀] using hall.2.2))),
          Units.ext (QuaternionAlgebra.ext rfl
            (by simpa [δ₀, QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one] using hall.1.symm)
            (by simpa [δ₀, QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one] using hall.2.1.symm)
            (by simpa [δ₀, QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one] using hall.2.2.symm))⟩
      have hex : ∃ b₀ : F, x₀ = b₀ • δ₀ := by
        rcases hne with hi | hj | hk
        · exact ⟨x₀.imI / δ₀.imI, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp [div_mul_cancel₀ _ hi])
            (by simp; field_simp [hi]; exact hij.symm) (by simp; field_simp [hi]; exact hik.symm)⟩
        · exact ⟨x₀.imJ / δ₀.imJ, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp; field_simp [hj]; exact hij)
            (by simp [div_mul_cancel₀ _ hj]) (by simp; field_simp [hj]; exact hjk.symm)⟩
        · exact ⟨x₀.imK / δ₀.imK, QuaternionAlgebra.ext (by simp [x₀, δ₀]) (by simp; field_simp [hk]; exact hik)
            (by simp; field_simp [hk]; exact hjk) (by simp [div_mul_cancel₀ _ hk])⟩
      obtain ⟨b₀, hb₀⟩ := hex
      let a₀ := x.re - b₀ * δ.val.re
      have hab : x = a₀ • 1 + b₀ • δ.val := by
        rw [show x = x.re • 1 + x₀ by ext <;> simp [x₀], hb₀]; ext <;> simp [a₀, δ₀]
      have hid : 4 * D.nrd x - (D.trd x) ^ 2 =
          b₀ ^ 2 * (4 * D.nrd δ.val - (D.trd δ.val) ^ 2) := by
        rw [hab]; simp [QuatAlg.nrd, quatNrd, QuatAlg.trd, quatTrd]; ring
      have hrem := congrArg (realEmb τ) hid
      simp only [hnrd, map_sub, map_mul, map_pow, map_ofNat, mul_one] at hrem
      have hpos : 0 ≤ realEmb τ b₀ ^ 2 * (4 * realEmb τ (D.nrd δ.val) - realEmb τ (D.trd δ.val) ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith [show (realEmb τ (D.trd δ.val)) ^ 2 < 4 * realEmb τ (D.nrd δ.val) from hδ])
      linarith
    · have hn_nn := (realEmb_nrd_nonneg_of_ram (hcurve.2 τ hτ) (x - (D.trd x / 2) • 1)).1
      have hid : D.nrd (x - (D.trd x / 2) • 1) = D.nrd x - (D.trd x) ^ 2 / 4 := by
        simp [QuatAlg.nrd, quatNrd, QuatAlg.trd, quatTrd]; ring
      rw [hid, hnrd, map_sub, map_one, map_div₀, map_pow, map_ofNat] at hn_nn
      linarith
  rw [abs_le]; constructor <;> nlinarith

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_mul_sjl (D : QuatAlg F) (w : New.FinPlace F) (x y : D.atFinPlace w) :
    quatNrd (x * y) = quatNrd x * quatNrd y := by simp [quatNrd]; ring

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_conj_sjl (D : QuatAlg F) (w : New.FinPlace F)
    (u : (D.atFinPlace w)ˣ) (y : D.atFinPlace w) :
    quatNrd (u.inv * y * u.val) = quatNrd y := by
  rw [quatNrd_mul_sjl, quatNrd_mul_sjl, mul_comm (quatNrd u.inv) (quatNrd y), mul_assoc,
    ← quatNrd_mul_sjl, u.inv_val]
  simp [quatNrd]

omit [NumberField.IsTotallyReal F] in
lemma quatTrd_conj_sjl (D : QuatAlg F) (w : New.FinPlace F)
    (u : (D.atFinPlace w)ˣ) (y : D.atFinPlace w) :
    quatTrd (u.inv * y * u.val) = quatTrd y := by
  have hcomm (a b : D.atFinPlace w) : quatTrd (a * b) = quatTrd (b * a) := by simp [quatTrd]; ring
  rw [hcomm, ← mul_assoc, u.val_inv, one_mul]

omit [NumberField.IsTotallyReal F] in
lemma evalAt_diagEmb_sjl (D : QuatAlg F) (w : New.FinPlace F) (x : D.Carrierˣ) :
    (D.evalAt w (D.diagEmb x)).1 = quatMap (algebraMap F (New.LocField w)) x.1 :=
  QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ w)
    (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ w)
    (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ w) (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ w)

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_evalAt_diagEmb_sjl (D : QuatAlg F) (w : New.FinPlace F) (x : D.Carrierˣ) :
    quatNrd (D.evalAt w (D.diagEmb x)).1 = algebraMap F (New.LocField w) (D.nrd x.1) := by
  rw [evalAt_diagEmb_sjl]; simp [quatNrd, QuatAlg.nrd, quatMap]

omit [NumberField.IsTotallyReal F] in
lemma diagEmb_center_comm_adelic (D : QuatAlg F) (a : Fˣ) (q : D.QuatAdelic) :
    D.diagEmb (D.centerUnitsHom a) * q = q * D.diagEmb (D.centerUnitsHom a) := by
  apply Units.ext; simp only [Units.val_mul]
  change (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * (q : D.AdelicRing) =
    (q : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing)
  rw [show (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.1) from
    QuaternionAlgebra.ext (by simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap])
      (by simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap])
      (by simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap])
      (by simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]), Algebra.commutes]

end Lib.HilbertGalois.SJL
