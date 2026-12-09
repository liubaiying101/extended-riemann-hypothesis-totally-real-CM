module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.HilbertGalois.Carayol.ExistsCarayolPEL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-!
# Simultaneous Weak Approximation for Totally Real Fields

Provides `exists_weak_approx_fin_and_inf`: for a totally real number field `F`, simultaneous
approximation at any finite set `S : Finset (FinPlace F)` of finite places and all infinite
places `InfinitePlace F`, constructed elementarily from `exists_real_approx_at_place`, row
strict diagonal dominance, and `New.denseRange_algebraMap_finAdele`.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section WeakApprox

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma row_diagDom_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|) :
    M.det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx_ne, hx_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |x i|)
  have hx₀ : 0 < |x i₀| := by
    by_contra hle
    exact hx_ne (funext fun i ↦ abs_nonpos_iff.mp
      ((Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)).trans (by simpa [hi₀_max] using hle)))
  have hrow := congrFun hx_ker i₀
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  have hsplit : M i₀ i₀ * x i₀ = -∑ j ∈ Finset.univ.erase i₀, M i₀ j * x j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i₀ j * x j) (Finset.mem_univ i₀)] at hrow
    exact eq_neg_of_add_eq_zero_left hrow
  have hle1 : |M i₀ i₀| * |x i₀| ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |x j| := by
    rw [← abs_mul, hsplit, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
  have hle2 : ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |x j| ≤
      (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |x i₀| := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (hi₀_max ▸ Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j)) (abs_nonneg _)
  have hlt : (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |x i₀| < |M i₀ i₀| * |x i₀| :=
    mul_lt_mul_of_pos_right (hdom i₀) hx₀
  linarith

private lemma exists_diagDom_integer_basis (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] :
    ∃ a : InfinitePlace F → 𝓞 F,
      (Matrix.of fun τ τ' : InfinitePlace F ↦ Lib.HilbertModularForms.realEmb τ (a τ' : F)).det ≠ 0 := by
  let _ := ‹Algebra F New.Ω›
  let N : ℝ := Fintype.card (InfinitePlace F) + 1
  have hδ : (0 : ℝ) < 1 / (2 * N) := by positivity
  have h2n_top : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have he_ex : ∀ τ : InfinitePlace F, ∃ e : F,
      |Lib.HilbertModularForms.realEmb τ e - 1| < 1 / (2 * N) ∧
      ∀ τ' : InfinitePlace F, τ' ≠ τ → |Lib.HilbertModularForms.realEmb τ' e| < 1 / (2 * N) := by
    intro τ
    obtain ⟨u, hu0, hu_gt⟩ := exists_real_approx_at_place τ (1 / 2) 2 (by norm_num)
    have ht0 : Tendsto (fun n : ℕ ↦ (1 + (Lib.HilbertModularForms.realEmb τ u) ^ (2 * n))⁻¹ - 1)
        atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℕ ↦ (Lib.HilbertModularForms.realEmb τ u) ^ (2 * n)) atTop (nhds 0) :=
        ((tendsto_pow_atTop_nhds_zero_iff).mpr (by simpa [abs_lt] using lt_of_lt_of_le hu0 (by norm_num))).comp h2n_top
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hp).inv₀ (by norm_num)
      simpa using h1.sub_const 1
    have ht_ne : ∀ τ' : InfinitePlace F, τ' ≠ τ →
        Tendsto (fun n : ℕ ↦ |(1 + (Lib.HilbertModularForms.realEmb τ' u) ^ (2 * n))⁻¹|) atTop (nhds 0) := by
      intro τ' hτ'
      have hg : Tendsto (fun n : ℕ ↦ |Lib.HilbertModularForms.realEmb τ' u| ^ (2 * n)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by linarith [hu_gt τ' hτ'])).comp h2n_top
      have hsq : ∀ n : ℕ, (Lib.HilbertModularForms.realEmb τ' u) ^ (2 * n) =
          |Lib.HilbertModularForms.realEmb τ' u| ^ (2 * n) := fun n ↦ by
        rw [pow_mul, pow_mul, sq_abs]
      simp_rw [hsq]
      have hpos : Tendsto (fun n : ℕ ↦ 1 + |Lib.HilbertModularForms.realEmb τ' u| ^ (2 * n)) atTop atTop :=
        tendsto_const_nhds.add_atTop hg
      simpa [abs_of_nonneg] using tendsto_inv_atTop_zero.comp hpos |>.abs
    have hev0 := ht0.eventually (Metric.ball_mem_nhds 0 hδ)
    have hev_all : ∀ᶠ n : ℕ in atTop, ∀ τ' : InfinitePlace F, τ' ≠ τ →
        |(1 + (Lib.HilbertModularForms.realEmb τ' u) ^ (2 * n))⁻¹| < 1 / (2 * N) := by
      rw [eventually_all]
      exact fun τ' ↦ if h : τ' = τ then Eventually.of_forall fun _ hne ↦ absurd h hne
        else (ht_ne τ' h).eventually (gt_mem_nhds hδ) |>.mono fun _ hn _ ↦ hn
    obtain ⟨n, hn0, hn_all⟩ := (hev0.and hev_all).exists
    have hden_ne : (1 : F) + u ^ (2 * n) ≠ 0 := by
      intro h0
      have h1 := congrArg (Lib.HilbertModularForms.realEmb τ) h0
      simp only [map_add, map_one, map_pow, map_zero] at h1
      have hsq : 0 ≤ (Lib.HilbertModularForms.realEmb τ u) ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      linarith
    refine ⟨(1 + u ^ (2 * n))⁻¹, ?_, ?_⟩
    · simpa [map_inv₀, map_add, map_one, map_pow, Real.dist_eq] using hn0
    · intro τ' hτ'
      simpa [map_inv₀, map_add, map_one, map_pow] using hn_all τ' hτ'
  choose e he_self he_other using he_ex
  obtain ⟨⟨b, hb_nz⟩, hb_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) e
  choose a ha using hb_int
  have hb0 : (b : F) ≠ 0 := Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hb_nz)
  refine ⟨a, row_diagDom_det_ne_zero _ fun τ ↦ ?_⟩
  have hM_eq (τ' : InfinitePlace F) :
      Lib.HilbertModularForms.realEmb τ (a τ' : F) =
        Lib.HilbertModularForms.realEmb τ (b : F) * Lib.HilbertModularForms.realEmb τ (e τ') := by
    simpa [Algebra.smul_def] using congrArg (Lib.HilbertModularForms.realEmb τ) (ha τ')
  have hb_abs : 0 < |Lib.HilbertModularForms.realEmb τ (b : F)| :=
    abs_pos.mpr ((map_ne_zero_iff _ (Lib.HilbertModularForms.realEmb τ).injective).mpr hb0)
  have hdiag : |Lib.HilbertModularForms.realEmb τ (b : F)| * (1 - 1 / (2 * N)) <
      |Lib.HilbertModularForms.realEmb τ (a τ : F)| := by
    rw [hM_eq τ, abs_mul]
    have hge : 1 - 1 / (2 * N) < |Lib.HilbertModularForms.realEmb τ (e τ)| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (Lib.HilbertModularForms.realEmb τ (e τ))
      rw [abs_one, abs_sub_comm] at this; linarith [he_self τ]
    exact mul_lt_mul_of_pos_left hge hb_abs
  have hoff : ∑ τ' ∈ Finset.univ.erase τ, |Lib.HilbertModularForms.realEmb τ (a τ' : F)| ≤
      |Lib.HilbertModularForms.realEmb τ (b : F)| * ((Fintype.card (InfinitePlace F) : ℝ) / (2 * N)) := by
    calc ∑ τ' ∈ Finset.univ.erase τ, |Lib.HilbertModularForms.realEmb τ (a τ' : F)|
        ≤ ∑ _τ' ∈ Finset.univ.erase τ, |Lib.HilbertModularForms.realEmb τ (b : F)| * (1 / (2 * N)) := by
          refine Finset.sum_le_sum fun τ' hτ' ↦ ?_
          rw [hM_eq τ', abs_mul]
          exact mul_le_mul_of_nonneg_left (he_other τ' τ (Finset.ne_of_mem_erase hτ').symm).le (abs_nonneg _)
      _ ≤ (Fintype.card (InfinitePlace F) : ℝ) * (|Lib.HilbertModularForms.realEmb τ (b : F)| * (1 / (2 * N))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
      _ = |Lib.HilbertModularForms.realEmb τ (b : F)| * ((Fintype.card (InfinitePlace F) : ℝ) / (2 * N)) := by ring
  have hfrac : (Fintype.card (InfinitePlace F) : ℝ) / (2 * N) < 1 - 1 / (2 * N) := by
    dsimp [N]; rw [div_lt_iff₀ (by positivity)]
    have hpos : (0 : ℝ) < 2 * (Fintype.card (InfinitePlace F) + 1 : ℝ) := by positivity
    nlinarith [div_mul_cancel₀ (1 : ℝ) hpos.ne']
  simp only [Matrix.of_apply]
  linarith [mul_lt_mul_of_pos_left hfrac hb_abs]

/-- **Simultaneous Weak Approximation** for a totally real number field `F` at any finite set `S`
of finite places and all infinite places `InfinitePlace F`. -/
theorem exists_weak_approx_fin_and_inf (S : Finset (New.FinPlace F))
    (x_loc : ∀ v ∈ S, New.LocField v)
    {δ : WithZero (Multiplicative ℤ)} (hδ : 0 < δ)
    (y_inf : InfinitePlace F → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : F,
      (∀ (v : New.FinPlace F) (hv : v ∈ S),
        Valued.v (algebraMap F (New.LocField v) x - x_loc v hv) ≤ δ) ∧
      (∀ τ : InfinitePlace F, |Lib.HilbertModularForms.realEmb τ x - y_inf τ| < ε) := by
  classical
  -- Step 1: approximate `x_loc` on `S` via `New.denseRange_algebraMap_finAdele`.
  let x_ad : New.𝔸f F := ∑ v ∈ S.attach, New.singleAdele v.1 (x_loc v.1 v.2)
  have hx_ad (v : New.FinPlace F) (hv : v ∈ S) : x_ad v = x_loc v hv := by
    have ha : ∀ u ∈ S.attach, u ≠ ⟨v, hv⟩ → New.evalAt v (New.singleAdele u.1 (x_loc u.1 u.2)) = 0 :=
      fun u _ hu ↦ New.singleAdele_of_ne (fun h ↦ hu (Subtype.ext h.symm)) _
    rw [← New.evalAt_apply, map_sum,
      Finset.sum_eq_single ⟨v, hv⟩ ha (fun h ↦ absurd (Finset.mem_attach S ⟨v, hv⟩) h),
      New.evalAt_apply, New.singleAdele_same]
  have hπ_ex (v : New.FinPlace F) : ∃ π : New.LocField v, π ≠ 0 ∧ Valued.v π < δ := by
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hδ.ne'
    let m : ℤ := Multiplicative.toAdd g
    let k : ℕ := m.natAbs + 1
    refine ⟨(New.uniformizer v).val ^ k, pow_ne_zero k (New.uniformizer v).ne_zero, ?_⟩
    rw [map_pow, New.v_uniformizer, ← hg]
    change ((Multiplicative.ofAdd (-1 : ℤ) ^ k : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) <
      ((Multiplicative.ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
    rw [WithZero.coe_lt_coe, ← ofAdd_nsmul, Multiplicative.ofAdd_lt]
    simp only [nsmul_eq_mul, mul_neg_one]; omega
  choose π hπ0 hπ_lt using hπ_ex
  let U : Set (New.𝔸f F) :=
    ⋂ v ∈ S, New.evalAt v ⁻¹' {y | Valued.v.restrict (y - x_ad v) < Valued.v.restrict (π v)}
  have hU_open : IsOpen U := S.finite_toSet.isOpen_biInter fun v _ ↦
    (Valued.isOpen_ball (New.LocField v) (Valued.v.restrict (π v))).preimage
      ((continuous_sub_right (x_ad v)).comp (New.continuous_evalAt v))
  have hx_mem : x_ad ∈ U := Set.mem_biInter fun v _ ↦ by
    change Valued.v.restrict (x_ad v - x_ad v) < Valued.v.restrict (π v)
    rw [sub_self, Valued.v.restrict_lt_iff, map_zero, pos_iff_ne_zero]
    simp [hπ0 v]
  obtain ⟨a, ha_U⟩ := New.denseRange_algebraMap_finAdele.exists_mem_open hU_open ⟨x_ad, hx_mem⟩
  have ha_fin (v : New.FinPlace F) (hv : v ∈ S) :
      Valued.v (algebraMap F (New.LocField v) a - x_loc v hv) ≤ δ := by
    have hlt := Set.mem_iInter₂.mp ha_U v hv
    rw [← hx_ad v hv]
    exact ((Valued.v.restrict_lt_iff.mp hlt).trans (hπ_lt v)).le
  -- Step 2: build integral basis `a_inf` and adjust by `(L * c / m) * a_inf` at infinity.
  obtain ⟨a_inf, hdet⟩ := exists_diagDom_integer_basis F
  let M : Matrix (InfinitePlace F) (InfinitePlace F) ℝ :=
    Matrix.of fun τ τ' ↦ Lib.HilbertModularForms.realEmb τ (a_inf τ' : F)
  let w : InfinitePlace F → ℝ := Matrix.mulVec M⁻¹ (fun τ ↦ y_inf τ - Lib.HilbertModularForms.realEmb τ a)
  let Q₀ : ℕ := ∏ v ∈ S, v.q
  have hQ₀_pos : 0 < Q₀ := Finset.prod_pos fun v _ ↦ Nat.pos_of_ne_zero v.q_ne_zero
  have hv_Q₀ (v : New.FinPlace F) (hv : v ∈ S) : Valued.v (algebraMap F (New.LocField v) (Q₀ : F)) < 1 := by
    have hv_vq : (v.q : 𝓞 F) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      have hq_card : v.q = Nat.card (𝓞 F ⧸ v.asIdeal) := by
        rw [New.FinPlace.q, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
      have : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hq_card ▸ v.q_ne_zero)
      let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
      rw [hq_card, Nat.card_eq_fintype_card, ← nsmul_one]; exact card_nsmul_eq_zero
    have hq_lt : Valued.v (algebraMap F (New.LocField v) (v.q : F)) < 1 := by
      change Valued.v (algebraMap F (New.LocField v) ((v.q : 𝓞 F) : F)) < 1
      rw [New.v_algebraMap_eq_intValuation]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mpr hv_vq
    have hprod_le : Valued.v (algebraMap F (New.LocField v) ((∏ u ∈ S.erase v, u.q : ℕ) : F)) ≤ 1 := by
      rw [show ((∏ u ∈ S.erase v, u.q : ℕ) : F) = (((∏ u ∈ S.erase v, u.q : ℕ) : 𝓞 F) : F) by simp,
        New.v_algebraMap_eq_intValuation]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v _
    have hsplit : (Q₀ : F) = (v.q : F) * ((∏ u ∈ S.erase v, u.q : ℕ) : F) := by
      simp only [Q₀, ← Finset.mul_prod_erase S New.FinPlace.q hv, Nat.cast_mul]
    rw [hsplit, map_mul, map_mul]
    exact mul_lt_one_of_lt_of_le hq_lt hprod_le
  have hk_ex : ∃ k : ℕ, ∀ v ∈ S, Valued.v (algebraMap F (New.LocField v) ((Q₀ ^ k : ℕ) : F)) ≤ δ := by
    choose k_v hk_v using fun v : S ↦
      eventually_atTop.mp ((Valued.tendsto_zero_pow_of_v_lt_one (hv_Q₀ v.1 v.2)).eventually
        ((Valued.isOpen_ball (New.LocField v.1) (Valued.v.restrict (π v.1))).mem_nhds
          (by change Valued.v.restrict (0 : New.LocField v.1) < Valued.v.restrict (π v.1)
              rw [Valued.v.restrict_lt_iff, map_zero, pos_iff_ne_zero]; simp [hπ0 v.1])))
    refine ⟨S.attach.sup k_v, fun v hv ↦ ?_⟩
    have hlt := hk_v ⟨v, hv⟩ _ (Finset.le_sup (Finset.mem_attach S ⟨v, hv⟩))
    have hlt' : Valued.v (algebraMap F (New.LocField v) ((Q₀ ^ (S.attach.sup k_v) : ℕ) : F)) < Valued.v (π v) := by
      simpa [Nat.cast_pow, map_pow] using Valued.v.restrict_lt_iff.mp hlt
    exact (hlt'.trans (hπ_lt v)).le
  obtain ⟨k, hk⟩ := hk_ex
  let L : ℕ := Q₀ ^ k
  have hL_pos : 0 < L := pow_pos hQ₀_pos k
  let C : ℝ := 1 + ∑ τ : InfinitePlace F, ∑ τ' : InfinitePlace F, |M τ τ'|
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ (L : ℝ) / ((1 + N * Q₀ : ℕ) : ℝ) * C < ε := by
    obtain ⟨N, hN1⟩ := exists_nat_gt ((L : ℝ) * C / (ε * Q₀))
    refine ⟨max N 1, by omega, ?_⟩
    have hm_gt : (L : ℝ) * C / ε < ((1 + max N 1 * Q₀ : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ (max N 1 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
      have h2 : (L : ℝ) * C / ε < (N : ℝ) * Q₀ := by
        rw [div_lt_iff₀ (mul_pos hε (Nat.cast_pos.mpr hQ₀_pos))] at hN1
        rw [div_lt_iff₀ hε]; linarith
      have h3 : (N : ℝ) * Q₀ ≤ ((max N 1 : ℕ) : ℝ) * Q₀ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ((1 + max N 1 * Q₀ : ℕ) : ℝ)), mul_comm ε]
    exact (div_lt_iff₀ hε).mp hm_gt
  let m : ℕ := 1 + N * Q₀
  have hm_pos : 0 < m := by omega
  have hm_unit (v : New.FinPlace F) (hv : v ∈ S) :
      Valued.v (algebraMap F (New.LocField v) (m : F)) = 1 := by
    have hm_not : (m : 𝓞 F) ∉ v.asIdeal := by
      intro hm_in
      have hQ_in : ((N * Q₀ : ℕ) : 𝓞 F) ∈ v.asIdeal := by
        have hvd : (v.q : 𝓞 F) ∣ ((N * Q₀ : ℕ) : 𝓞 F) := by
          refine ⟨((N * ∏ u ∈ S.erase v, u.q : ℕ) : 𝓞 F), ?_⟩
          have hmul : N * Q₀ = v.q * (N * ∏ u ∈ S.erase v, u.q) := by
            rw [show Q₀ = ∏ u ∈ S, u.q from rfl, ← Finset.mul_prod_erase S New.FinPlace.q hv]; ring
          exact_mod_cast hmul
        have hv_vq : (v.q : 𝓞 F) ∈ v.asIdeal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
          have hq_card : v.q = Nat.card (𝓞 F ⧸ v.asIdeal) := by
            rw [New.FinPlace.q, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
          have : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hq_card ▸ v.q_ne_zero)
          let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
          rw [hq_card, Nat.card_eq_fintype_card, ← nsmul_one]; exact card_nsmul_eq_zero
        exact v.asIdeal.mem_of_dvd hvd hv_vq
      have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
        have hsub : ((m : 𝓞 F) - ((N * Q₀ : ℕ) : 𝓞 F)) = 1 := by
          simp [m, add_sub_cancel_right]
        rw [← hsub]; exact v.asIdeal.sub_mem hm_in hQ_in
      exact v.asIdeal.ne_top_iff_one.mp v.isMaximal.ne_top h1
    rw [show (m : F) = ((m : 𝓞 F) : F) by simp]
    exact New.v_algebraMap_eq_one hm_not
  let c : InfinitePlace F → ℤ := fun τ' ↦ ⌊((m : ℝ) / (L : ℝ)) * w τ'⌋
  let z : F := ∑ τ' : InfinitePlace F, ((L : F) * (c τ' : F) / (m : F)) * (a_inf τ' : F)
  refine ⟨a + z, fun v hv ↦ ?_, fun τ ↦ ?_⟩
  · have hadd : algebraMap F (New.LocField v) (a + z) - x_loc v hv =
        (algebraMap F (New.LocField v) a - x_loc v hv) + algebraMap F (New.LocField v) z := by
      rw [map_add]; ring
    rw [hadd]
    refine (Valued.v.map_add _ _).trans (max_le (ha_fin v hv) ?_)
    have hz_term (τ' : InfinitePlace F) :
        Valued.v (algebraMap F (New.LocField v) (((L : F) * (c τ' : F) / (m : F)) * (a_inf τ' : F))) ≤ δ := by
      have hdiv_eq : algebraMap F (New.LocField v) (((L : F) * (c τ' : F) / (m : F)) * (a_inf τ' : F)) =
          algebraMap F (New.LocField v) (L : F) * algebraMap F (New.LocField v) (c τ' : F) /
            algebraMap F (New.LocField v) (m : F) * algebraMap F (New.LocField v) (a_inf τ' : F) := by
        simp [map_mul, map_div₀]
      rw [hdiv_eq, map_mul, map_div₀, map_mul, hm_unit v hv, div_one]
      have hL_le : Valued.v (algebraMap F (New.LocField v) (L : F)) ≤ δ := by
        simpa [L, Nat.cast_pow] using hk v hv
      have hc_le : Valued.v (algebraMap F (New.LocField v) (c τ' : F)) ≤ 1 := by
        change Valued.v (algebraMap F (New.LocField v) (((c τ' : ℤ) : 𝓞 F) : F)) ≤ 1
        rw [New.v_algebraMap_eq_intValuation]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v _
      have ha_le : Valued.v (algebraMap F (New.LocField v) (a_inf τ' : F)) ≤ 1 := by
        rw [New.v_algebraMap_eq_intValuation]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v _
      calc Valued.v (algebraMap F (New.LocField v) (L : F)) *
            Valued.v (algebraMap F (New.LocField v) (c τ' : F)) *
            Valued.v (algebraMap F (New.LocField v) (a_inf τ' : F))
          ≤ δ * 1 * 1 := mul_le_mul' (mul_le_mul' hL_le hc_le) ha_le
        _ = δ := by simp
    have hsum_le : Valued.v (algebraMap F (New.LocField v) z) ≤ δ := by
      simp only [z, map_sum]
      exact Valued.v.map_sum_le (fun τ' _ ↦ hz_term τ')
    exact hsum_le
  · have htarget : y_inf τ - Lib.HilbertModularForms.realEmb τ a = ∑ τ', M τ τ' * w τ' := by
      have hMw : Matrix.mulVec M w = fun τ ↦ y_inf τ - Lib.HilbertModularForms.realEmb τ a := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using (congrFun hMw τ).symm
    have hz_real : Lib.HilbertModularForms.realEmb τ z =
        ∑ τ' : InfinitePlace F, ((L : ℝ) * (c τ' : ℝ) / (m : ℝ)) * M τ τ' := by
      simp [z, M, map_sum, map_mul, map_div₀, map_natCast, map_intCast]
    have hsub : Lib.HilbertModularForms.realEmb τ (a + z) - y_inf τ =
        ((L : ℝ) / (m : ℝ)) * ∑ τ' : InfinitePlace F,
          M τ τ' * ((c τ' : ℝ) - ((m : ℝ) / (L : ℝ)) * w τ') := by
      rw [map_add, show Lib.HilbertModularForms.realEmb τ a + Lib.HilbertModularForms.realEmb τ z - y_inf τ =
        Lib.HilbertModularForms.realEmb τ z - (y_inf τ - Lib.HilbertModularForms.realEmb τ a) by ring,
        hz_real, htarget, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ' _ ↦ ?_
      have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
      have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
      field_simp
    have hc_bd (τ' : InfinitePlace F) : |(c τ' : ℝ) - ((m : ℝ) / (L : ℝ)) * w τ'| ≤ 1 := by
      have h1 : (c τ' : ℝ) ≤ ((m : ℝ) / (L : ℝ)) * w τ' := Int.floor_le _
      have h2 : ((m : ℝ) / (L : ℝ)) * w τ' < (c τ' : ℝ) + 1 := Int.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_bd : |∑ τ' : InfinitePlace F, M τ τ' * ((c τ' : ℝ) - ((m : ℝ) / (L : ℝ)) * w τ')| ≤ C := by
      calc |∑ τ' : InfinitePlace F, M τ τ' * ((c τ' : ℝ) - ((m : ℝ) / (L : ℝ)) * w τ')|
          ≤ ∑ τ' : InfinitePlace F, |M τ τ' * ((c τ' : ℝ) - ((m : ℝ) / (L : ℝ)) * w τ')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ τ' : InfinitePlace F, |M τ τ'| := by
            refine Finset.sum_le_sum fun τ' _ ↦ ?_
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc_bd τ')
        _ ≤ ∑ τ₀' : InfinitePlace F, ∑ τ' : InfinitePlace F, |M τ₀' τ'| :=
            Finset.single_le_sum (fun τ₀' _ ↦ Finset.sum_nonneg fun τ' _ ↦ abs_nonneg (M τ₀' τ')) (Finset.mem_univ τ)
        _ ≤ C := by dsimp [C]; linarith
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_lt hN.2

end WeakApprox

end Lib.HilbertGalois.Carayol

