module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.ClassField.Places.ValuationSubrings
import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR


section LocalRamHelpers

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma q_eq_below_of_ram {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    w.q = (w.below F).q := by
  let F₀ := quadExtField F d
  have : IsGalois F F₀ := isGalois_quadExtField F d
  let v := w.below F
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2, hram] at hmul
  have hfin : {u : New.FinPlace F₀ | u.below F = v}.Finite :=
    Set.finite_of_ncard_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hmul; omega)
  have hpos : 0 < {u : New.FinPlace F₀ | u.below F = v}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨w, rfl⟩
  have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hpow := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  rw [hf1, pow_one] at hpow
  exact hpow.symm

lemma hensel_sq_locField {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {c x₀ : New.LocField v} (hx₀ : Valued.v x₀ = 1)
    (hdiff : Valued.v (x₀ ^ 2 - c) < Valued.v (4 : New.LocField v)) :
    ∃ x : New.LocField v, x ^ 2 = c ∧ Valued.v (x - x₀) < Valued.v (2 : New.LocField v) := by
  have hx₀_ne : x₀ ≠ 0 := Valued.v.zero_iff.not.mp (hx₀ ▸ one_ne_zero)
  let r := Valued.v ((x₀ ^ 2 - c) / (4 : New.LocField v))
  have h4_ne : (4 : New.LocField v) ≠ 0 := by norm_num
  have h4v_ne : Valued.v (4 : New.LocField v) ≠ 0 := Valued.v.zero_iff.not.mpr h4_ne
  have h4v_pos : 0 < Valued.v (4 : New.LocField v) := pos_iff_ne_zero.mpr h4v_ne
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [map_div₀, div_eq_mul_inv]
    calc Valued.v (x₀ ^ 2 - c) * (Valued.v (4 : New.LocField v))⁻¹
        < Valued.v (4 : New.LocField v) * (Valued.v (4 : New.LocField v))⁻¹ :=
          mul_lt_mul_of_pos_right hdiff (pos_iff_ne_zero.mpr (inv_ne_zero h4v_ne))
      _ = 1 := mul_inv_cancel₀ h4v_ne
  by_cases hr0 : r = 0
  · refine ⟨x₀, ?_, ?_⟩
    · have hnum : Valued.v (x₀ ^ 2 - c) = 0 := by
        dsimp only [r] at hr0; rw [map_div₀, div_eq_zero_iff] at hr0; exact hr0.resolve_right h4v_ne
      exact sub_eq_zero.mp (Valued.v.zero_iff.mp hnum)
    · simpa using pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr (by norm_num : (2 : New.LocField v) ≠ 0))
  let x : ℕ → New.LocField v := Nat.rec x₀ fun _ y ↦ (y ^ 2 + c) / ((2 : New.LocField v) * y)
  have h2_ne : (2 : New.LocField v) ≠ 0 := by norm_num
  have h2v_ne : Valued.v (2 : New.LocField v) ≠ 0 := Valued.v.zero_iff.not.mpr h2_ne
  have h2v_pos : 0 < Valued.v (2 : New.LocField v) := pos_iff_ne_zero.mpr h2v_ne
  have h4_eq : (4 : New.LocField v) = 2 ^ 2 := by norm_num
  have h2_le : Valued.v (2 : New.LocField v) ≤ 1 := by
    rw [one_add_one_eq_two.symm]
    exact (Valuation.map_add _ 1 1).trans (max_le (by simp) (by simp))
  have hstep (n : ℕ) (hxn : Valued.v (x n) = 1) :
      x (n + 1) - x n = (c - x n ^ 2) / ((2 : New.LocField v) * x n) ∧
      x (n + 1) ^ 2 - c = ((x n ^ 2 - c) / ((2 : New.LocField v) * x n)) ^ 2 := by
    have hxn_ne : x n ≠ 0 := Valued.v.zero_iff.not.mp (hxn ▸ one_ne_zero)
    have h2xn_ne : (2 : New.LocField v) * x n ≠ 0 := mul_ne_zero h2_ne hxn_ne
    have hx1 : x (n + 1) = (x n ^ 2 + c) / ((2 : New.LocField v) * x n) := rfl
    refine ⟨?_, ?_⟩ <;> rw [hx1] <;> field_simp [h2xn_ne, h2_ne, hxn_ne] <;> ring
  have hx_step (n : ℕ) : Valued.v (x n) = 1 ∧
      Valued.v ((x n ^ 2 - c) / (4 : New.LocField v)) ≤ r ^ (n + 1) := by
    induction n with
    | zero => exact ⟨hx₀, by simp [x, r]⟩
    | succ n ih =>
      obtain ⟨hsub, hsq⟩ := hstep n ih.1
      have h2x_val : Valued.v ((2 : New.LocField v) * x n) = Valued.v (2 : New.LocField v) := by
        rw [map_mul, ih.1, mul_one]
      have h4_val : Valued.v (4 : New.LocField v) = Valued.v (2 : New.LocField v) ^ 2 := by
        rw [h4_eq, map_pow]
      have hlt : Valued.v (x (n + 1) - x n) < 1 := by
        rw [hsub, map_div₀, Valuation.map_sub_swap, h2x_val]
        have hlt1 : Valued.v ((x n ^ 2 - c) / (4 : New.LocField v)) < 1 :=
          ih.2.trans_lt (pow_lt_one₀ zero_le hr_lt (Nat.succ_ne_zero n))
        have hlt2 : Valued.v (x n ^ 2 - c) < Valued.v (2 : New.LocField v) ^ 2 := by
          rw [← h4_val]; rw [map_div₀, div_eq_mul_inv] at hlt1
          simpa [mul_assoc, inv_mul_cancel₀ h4v_ne] using mul_lt_mul_of_pos_right hlt1 h4v_pos
        have hlt3 : Valued.v (x n ^ 2 - c) / Valued.v (2 : New.LocField v) < Valued.v (2 : New.LocField v) := by
          rw [div_eq_mul_inv]
          simpa [pow_two, mul_assoc, mul_inv_cancel₀ h2v_ne] using
            mul_lt_mul_of_pos_right hlt2 (pos_iff_ne_zero.mpr (inv_ne_zero h2v_ne))
        exact hlt3.trans_le h2_le
      refine ⟨ih.1 ▸ Valuation.map_eq_of_sub_lt _ (ih.1 ▸ hlt), ?_⟩
      rw [hsq, map_div₀, map_pow, map_div₀, h2x_val, h4_val, div_pow, div_eq_mul_inv,
        div_eq_mul_inv (Valued.v (x n ^ 2 - c) ^ 2), ← inv_pow, mul_assoc, ← mul_pow,
        ← pow_two ((Valued.v (2 : New.LocField v))⁻¹), inv_pow, ← mul_pow, ← div_eq_mul_inv, ← h4_val, ← map_div₀]
      calc Valued.v ((x n ^ 2 - c) / (4 : New.LocField v)) ^ 2 ≤ (r ^ (n + 1)) ^ 2 := pow_le_pow_left' ih.2 2
        _ = r ^ (n + 1) * r ^ (n + 1) := sq _
        _ ≤ r ^ (n + 1) * r := mul_le_mul_of_nonneg_left
            (pow_le_of_le_one zero_le hr_lt.le (Nat.succ_ne_zero n)) zero_le
        _ = r ^ (n + 2) := (pow_succ _ _).symm
  have hstep_bound (n : ℕ) :
      Valued.v (x (n + 1) - x n) ≤ Valued.v (2 : New.LocField v) * r ^ (n + 1) := by
    obtain ⟨hsub, _⟩ := hstep n (hx_step n).1
    have h2x_val : Valued.v ((2 : New.LocField v) * x n) = Valued.v (2 : New.LocField v) := by
      rw [map_mul, (hx_step n).1, mul_one]
    have h4_val : Valued.v (4 : New.LocField v) = Valued.v (2 : New.LocField v) ^ 2 := by
      rw [h4_eq, map_pow]
    rw [hsub, map_div₀, Valuation.map_sub_swap, h2x_val,
      show Valued.v (x n ^ 2 - c) / Valued.v (2 : New.LocField v) =
        Valued.v (2 : New.LocField v) * Valued.v ((x n ^ 2 - c) / (4 : New.LocField v)) by
        rw [map_div₀, h4_val, pow_two (Valued.v (2 : New.LocField v)), div_eq_mul_inv, div_eq_mul_inv,
          mul_inv, mul_left_comm (Valued.v (2 : New.LocField v)),
          ← mul_assoc (Valued.v (2 : New.LocField v)), mul_inv_cancel₀ h2v_ne, one_mul]]
    exact mul_le_mul_of_nonneg_left (hx_step n).2 zero_le
  have hdiff_tail (N k : ℕ) :
      Valued.v (x (N + k) - x N) ≤ Valued.v (2 : New.LocField v) * r ^ (N + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, ← sub_add_sub_cancel (x (N + k + 1)) (x (N + k)) (x N)]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      exact (hstep_bound (N + k)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right_of_le_one' hr_lt.le (by omega)) zero_le)
  have hr_tend (γ : (Valued.v (R := New.LocField v)).ValueGroup₀ˣ) :
      ∃ N : ℕ, r ^ (N + 1) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hr0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    have hk_add : Multiplicative.toAdd k ≤ -1 :=
      Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp (hk ▸ hr_lt : (k : WithZero (Multiplicative ℤ)) < 1))
    refine ⟨(Multiplicative.toAdd m).natAbs + 1, ?_⟩
    rw [← hm, ← hk, ← WithZero.coe_pow, WithZero.coe_lt_coe]
    change Multiplicative.toAdd (k ^ ((Multiplicative.toAdd m).natAbs + 1 + 1)) < Multiplicative.toAdd m
    rw [toAdd_pow, nsmul_eq_mul]
    have hm_le : -((Multiplicative.toAdd m).natAbs : ℤ) ≤ Multiplicative.toAdd m := by
      have := neg_abs_le (Multiplicative.toAdd m)
      rwa [Int.abs_eq_natAbs] at this
    have hmul_le : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℤ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      have := mul_le_mul_of_nonneg_left hk_add (by omega : (0 : ℤ) ≤ (Multiplicative.toAdd m).natAbs + 1 + 1)
      linarith
    have hmul_nat : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℕ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      convert hmul_le using 2; push_cast; rfl
    linarith
  have hcauchy : CauchySeq x := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity (New.LocField v) _).mem_iff.mp hs
    obtain ⟨N, hN⟩ := hr_tend γ
    refine ⟨N, fun m hm n hn ↦ hγ ?_⟩
    change Valued.v.restrict (x n - x m) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding, ← sub_add_sub_cancel (x n) (x N) (x m)]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (hdiff_tail N k).trans_lt ((mul_le_of_le_one_left zero_le h2_le).trans_lt hN)
    · rw [Valuation.map_sub_swap]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact (hdiff_tail N k).trans_lt ((mul_le_of_le_one_left zero_le h2_le).trans_lt hN)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzero : Filter.Tendsto (fun n ↦ (x n ^ 2 - c) / (4 : New.LocField v)) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero (New.LocField v) _).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := hr_tend γ
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    change Valued.v.restrict ((x n ^ 2 - c) / (4 : New.LocField v)) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((hx_step n).2.trans (pow_le_pow_right_of_le_one' hr_lt.le (Nat.succ_le_succ hn))) hN
  have hL_sq : L ^ 2 = c := by
    have h1 : Filter.Tendsto (fun n ↦ (x n ^ 2 - c) / (4 : New.LocField v)) Filter.atTop
        (nhds ((L ^ 2 - c) / (4 : New.LocField v))) :=
      ((hL.pow 2).sub tendsto_const_nhds).div_const _
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (tendsto_nhds_unique h1 hzero)).resolve_right h4_ne)
  refine ⟨L, hL_sq, ?_⟩
  by_contra! hge
  have hopen : IsOpen {y : New.LocField v | Valued.v (y - L) < Valued.v (2 : New.LocField v)} := by
    simpa using (New.isOpen_v_lt (w := v) (Valued.v (2 : New.LocField v))).preimage
      (continuous_sub_right L)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL (hopen.mem_nhds (by simpa using h2v_pos)))
  have hN' : Valued.v (x N - L) < Valued.v (2 : New.LocField v) := hN N le_rfl
  have hxN : Valued.v (x N - x₀) ≤ Valued.v (2 : New.LocField v) * r := by
    simpa [x] using hdiff_tail 0 N
  have hlt1 : Valued.v (x N - x₀) < Valued.v (2 : New.LocField v) :=
    hxN.trans_lt (by simpa using mul_lt_mul_of_pos_left hr_lt h2v_pos)
  have hlt2 : Valued.v (L - x₀) < Valued.v (2 : New.LocField v) := by
    rw [← sub_add_sub_cancel L (x N) x₀]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rwa [Valuation.map_sub_swap]) hlt1)
  exact not_lt_of_ge hge hlt2

lemma v_locMap_ram_eq_sq {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (x : New.LocField (w.below F)) :
    Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl x) = Valued.v x ^ 2 := by
  let v := w.below F
  obtain ⟨e, he_ne, he_pow⟩ :=
    New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) (u := v) (w := w) rfl
  have he2 : e = 2 := by
    obtain ⟨a, ha⟩ := v.valuation_surjective F (WithZero.exp (-1))
    have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hvl := HeightOneSpectrum.valuation_liesOver (quadExtField F d) v w a
    rw [hram, ha] at hvl
    have hloc : Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl
        (algebraMap F (New.LocField v) a)) = Valued.v (algebraMap F (New.LocField v) a) ^ e :=
      he_pow _
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, New.v_algebraMap_eq_valuation,
      ha, ← hvl] at hloc
    have h_eq : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) ^ 2 = WithZero.exp (-1) ^ e :=
      hloc
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at h_eq
    simp only [smul_neg, neg_inj, nsmul_eq_mul, mul_one, Int.natCast_inj] at h_eq
    exact h_eq.symm
  rw [← he2]
  exact he_pow x

lemma two_not_mem_below_of_ram {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    (2 : 𝓞 F) ∉ (w.below F).asIdeal := by
  intro h2mem
  let v := w.below F
  have h2_lt : Valued.v (2 : New.LocField v) < 1 := by
    rw [show (2 : New.LocField v) = algebraMap F (New.LocField v) ((2 : 𝓞 F) : F) by
        rw [show ((2 : 𝓞 F) : F) = (2 : F) by exact map_ofNat (algebraMap (𝓞 F) F) 2, map_ofNat],
      New.v_algebraMap_eq_intValuation]
    exact (v.intValuation_lt_one_iff_mem 2).mpr h2mem
  have h2_pos : 0 < Valued.v (2 : New.LocField v) :=
    pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr (by norm_num))
  have hd_eq : (d : New.LocField v) = 1 + 8 * ((d / 8 : ℕ) : New.LocField v) := by
    have hnat : d = 1 + 8 * (d / 8) := by omega
    exact_mod_cast hnat
  have hdiff : Valued.v ((1 : New.LocField v) ^ 2 - (d : New.LocField v)) < Valued.v (4 : New.LocField v) := by
    rw [one_pow, hd_eq, show (1 : New.LocField v) - (1 + 8 * ((d / 8 : ℕ) : New.LocField v)) =
      -(8 * ((d / 8 : ℕ) : New.LocField v)) by ring, Valuation.map_neg, map_mul,
      show (8 : New.LocField v) = 2 ^ 3 by norm_num, show (4 : New.LocField v) = 2 ^ 2 by norm_num,
      map_pow, map_pow]
    have hq_le : Valued.v (((d / 8 : ℕ) : New.LocField v)) ≤ 1 := by
      rw [show ((d / 8 : ℕ) : New.LocField v) = algebraMap F (New.LocField v) (((d / 8 : ℕ) : 𝓞 F) : F) by
          rw [show (((d / 8 : ℕ) : 𝓞 F) : F) = ((d / 8 : ℕ) : F) by
              exact map_natCast (algebraMap (𝓞 F) F) (d / 8), map_natCast],
        New.v_algebraMap_eq_intValuation]
      exact v.intValuation_le_one _
    calc Valued.v (2 : New.LocField v) ^ 3 * Valued.v (((d / 8 : ℕ) : New.LocField v))
        ≤ Valued.v (2 : New.LocField v) ^ 3 * 1 := mul_le_mul_of_nonneg_left hq_le zero_le
      _ = Valued.v (2 : New.LocField v) ^ 2 * Valued.v (2 : New.LocField v) := by
          rw [mul_one, pow_succ]
      _ < Valued.v (2 : New.LocField v) ^ 2 * 1 :=
          mul_lt_mul_of_pos_left h2_lt (pow_pos h2_pos 2)
      _ = Valued.v (2 : New.LocField v) ^ 2 := mul_one _
  obtain ⟨r, hr_sq, _⟩ := hensel_sq_locField v (by simp) hdiff
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  have hsqrt_sq : (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) ^ 2 =
      (ι r) ^ 2 := by
    have hmem_sq : (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
      Subtype.ext (Rational.realQuadSqrt_sq d)
    rw [← map_pow, ← map_pow, hr_sq, hmem_sq, map_natCast, map_natCast]
  have hsqrt_mem : algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d) ∈ Set.range ι := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt_sq with h | h
    · exact ⟨r, h.symm⟩
    · exact ⟨-r, by rw [map_neg, h]⟩
  have hsub_range : ∀ z : quadExtField F d,
      algebraMap (quadExtField F d) (New.LocField w) z ∈ Set.range ι := by
    intro z
    have hint : IsIntegral F (Rational.realQuadSqrt d) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero,
        by simp [Rational.realQuadSqrt_sq]⟩
    obtain ⟨p, _, hp⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval z
    have h_aeval : ∀ q : Polynomial F,
        algebraMap (quadExtField F d) (New.LocField w) (Polynomial.aeval (quadExtSqrtMem F d) q) ∈ Set.range ι := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add]
        obtain ⟨a₁, ha₁⟩ := hp₁; obtain ⟨a₂, ha₂⟩ := hp₂
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
      | monomial n a =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow]
        obtain ⟨s, hs⟩ := hsqrt_mem
        have ha : algebraMap (quadExtField F d) (New.LocField w) (algebraMap F (quadExtField F d) a) ∈ Set.range ι :=
          ⟨algebraMap F (New.LocField v) a, by rw [New.locMap_algebraMap]⟩
        obtain ⟨b, hb⟩ := ha
        exact ⟨b * s ^ n, by rw [map_mul, map_pow, hb, hs]⟩
    have hgen : (IntermediateField.adjoin.powerBasis hint).gen = quadExtSqrtMem F d := rfl
    rw [hp, hgen]
    exact h_aeval p
  let U : Set (New.LocField w) := {y | Valued.v (y - (New.uniformizer w).val) < WithZero.exp (-1)}
  have hU_open : IsOpen U :=
    (New.isOpen_v_lt (w := w) (WithZero.exp (-1))).preimage (continuous_sub_right (New.uniformizer w).val)
  have hU_mem : (New.uniformizer w).val ∈ U := by simp [U, WithZero.exp_pos]
  obtain ⟨z, hzU⟩ := (w.denseRange_algebraMap (quadExtField F d)).exists_mem_open hU_open ⟨_, hU_mem⟩
  have hzv : Valued.v (algebraMap (quadExtField F d) (New.LocField w) z) = WithZero.exp (-1) := by
    have hsub : Valued.v (algebraMap (quadExtField F d) (New.LocField w) z - (New.uniformizer w).val) <
        Valued.v (New.uniformizer w).val := by
      simpa [U, New.v_uniformizer] using hzU
    rw [show algebraMap (quadExtField F d) (New.LocField w) z =
        (New.uniformizer w).val + (algebraMap (quadExtField F d) (New.LocField w) z - (New.uniformizer w).val) by ring,
      Valued.v.map_add_of_distinct_val (by simpa [New.v_uniformizer] using hsub.ne'),
      New.v_uniformizer]
    exact max_eq_left (by simpa [New.v_uniformizer] using hsub.le)
  obtain ⟨x, hx⟩ := hsub_range z
  have hsq_exp : Valued.v x ^ 2 = WithZero.exp (-1) := by
    rw [← v_locMap_ram_eq_sq w hram x, hx, hzv]
  have hx0 : Valued.v x ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (by rw [← hsq_exp, h0, zero_pow two_ne_zero])
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hx0
  rw [← hk, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hsq_exp
  have hlog : (2 : ℤ) * Multiplicative.toAdd k = -1 := by
    simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hsq_exp
  omega

lemma v_two_eq_one_of_ram {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    Valued.v (2 : New.LocField (w.below F)) = 1 := by
  have h2not := two_not_mem_below_of_ram hd8 w hram
  rw [show (2 : New.LocField (w.below F)) = algebraMap F (New.LocField (w.below F)) ((2 : 𝓞 F) : F) by
      rw [show ((2 : 𝓞 F) : F) = (2 : F) by exact map_ofNat (algebraMap (𝓞 F) F) 2, map_ofNat],
    New.v_algebraMap_eq_intValuation, (w.below F).intValuation_eq_one_iff]
  exact h2not

lemma two_ne_zero_resField_of_ram {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    (2 : New.ResField (w.below F)) ≠ 0 := by
  have h2not := two_not_mem_below_of_ram hd8 w hram
  rw [show (2 : New.ResField (w.below F)) = algebraMap (𝓞 F) (New.ResField (w.below F)) (2 : 𝓞 F) by
      rw [map_ofNat],
    Ne, New.algebraMap_ResField_eq_zero]
  exact h2not

lemma odd_q_of_ram {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    Odd (w.below F).q := by
  have h2ne : (2 : New.ResField (w.below F)) ≠ 0 := two_ne_zero_resField_of_ram hd8 w hram
  rw [← Nat.not_even_iff_odd]
  intro ⟨m, hm⟩
  let _ : Fintype (New.ResField (w.below F)) := Fintype.ofFinite _
  have hdvd : 2 ∣ Fintype.card (New.ResField (w.below F)) := by
    rw [← Nat.card_eq_fintype_card, New.card_ResField, hm]; exact ⟨m, by ring⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := New.ResField (w.below F)) 2 hdvd
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hx2 : (2 : ℕ) • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hx2
  exact h2ne ((mul_eq_zero.mp hx2).resolve_right hx0)

lemma locMap_gal_sq {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) (x : New.LocField w) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ
      (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = x := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  refine (w.denseRange_algebraMap (quadExtField F d)).eq (f := σ.comp σ) (g := RingHom.id _)
    (fun z ↦ ?_) ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ hwσ)) continuous_id x
  simp only [σ, RingHom.comp_apply, RingHom.id_apply, New.locMap_algebraMap]
  congr 1
  exact quadExtGalAut_sq F hσ z

lemma locMap_gal_comp_incl {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField (w.below F)) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ
      (New.locMap (algebraMap F (quadExtField F d)) rfl x) =
      New.locMap (algebraMap F (quadExtField F d)) rfl x := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  refine ((w.below F).denseRange_algebraMap F).eq (f := σ.comp ι) (g := ι)
    (fun a ↦ ?_) ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ rfl))
    (New.continuous_locMap _ rfl) x
  simp only [σ, ι, RingHom.comp_apply, New.locMap_algebraMap]
  congr 1
  exact (quadExtGalAut F d).commutes a

end LocalRamHelpers

end Lib.HilbertGalois.QBCR
