module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Polynomial Growth of Complex Rational Functions (`RatPolyGrowth`)

`exists_poly_of_rat_growth`: if `p, q, S ∈ ℂ[X_1, ..., X_g]` with `q ≠ 0, S ≠ 0` satisfy
`‖p(x)‖ ≤ C (1 + ∑_k ‖x_k‖)^N ‖q(x)‖` off `V(S)`, then `q ∣ p` and `r = p / q` has
`r.totalDegree ≤ N` (via continuity along lines, Nullstellensatz, UFD, and 1D scaling).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MvPolynomial Polynomial Topology
open scoped Classical Matrix Polynomial

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section RatGrowth

lemma continuous_mvPoly_eval {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    Continuous (fun x : Fin g → ℂ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

private lemma eval_eval₂_poly {g : ℕ} (P : MvPolynomial (Fin g) ℂ) (f : Fin g → ℂ[X]) (t : ℂ) :
    (P.eval₂ Polynomial.C f).eval t = MvPolynomial.eval (fun k ↦ (f k).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, hp]

lemma exists_eval_ne_zero_ℂ {g : ℕ} {P : MvPolynomial (Fin g) ℂ} (hP : P ≠ 0) :
    ∃ x : Fin g → ℂ, MvPolynomial.eval x P ≠ 0 := by
  by_contra! hall
  have hmem : P ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial (Fin g) ℂ))) := fun x _ ↦ hall x
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨m, hm⟩ := hmem
  rw [Ideal.mem_bot] at hm
  exact pow_ne_zero m hP hm

private lemma extend_le_off_zeroLocus {g : ℕ} {S : MvPolynomial (Fin g) ℂ} (hS : S ≠ 0)
    {f₁ f₂ : (Fin g → ℂ) → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ x : Fin g → ℂ, MvPolynomial.eval x S ≠ 0 → f₁ x ≤ f₂ x) :
    ∀ x : Fin g → ℂ, f₁ x ≤ f₂ x := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero_ℂ hS
  intro x
  let q : ℂ[X] := S.eval₂ Polynomial.C
    (fun k ↦ (1 - Polynomial.X) * Polynomial.C (x k) + Polynomial.X * Polynomial.C (x₀ k))
  have hq_ev (t : ℂ) : q.eval t = MvPolynomial.eval (fun k ↦ (1 - t) * x k + t * x₀ k) S := by
    rw [eval_eval₂_poly]; congr 2; funext k; simp; ring
  have hq_ne : q ≠ 0 := fun h0 ↦ hx₀ (by have := hq_ev 1; simpa [h0] using this.symm)
  let seq : ℕ → Fin g → ℂ := fun n k ↦
    (1 - ((n : ℂ) + 1)⁻¹) * x k + ((n : ℂ) + 1)⁻¹ * x₀ k
  have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm (n : ℕ) : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
      rw [norm_inv, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast; rfl
    simp_rw [hnorm]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hseq_tend : Tendsto seq atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun k ↦ by
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ)).sub ht0).mul_const (x k)).add (ht0.mul_const (x₀ k))
      simpa using h1
  have hseq_inj : Function.Injective (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) := fun m n hmn ↦ by
    have := add_right_cancel (inv_injective hmn); exact_mod_cast this
  have hfin : {n : ℕ | q.eval (((n : ℂ) + 1)⁻¹) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hq_ne).preimage hseq_inj.injOn
  have hev : ∀ᶠ n : ℕ in atTop, f₁ (seq n) ≤ f₂ (seq n) := by
    have hmem : {n : ℕ | q.eval (((n : ℂ) + 1)⁻¹) = 0}ᶜ ∈ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hfin.compl_mem_cofinite
    filter_upwards [hmem] with n hn
    exact h (seq n) (by rwa [← hq_ev])
  exact le_of_tendsto_of_tendsto (hf₁.continuousAt.tendsto.comp hseq_tend)
    (hf₂.continuousAt.tendsto.comp hseq_tend) hev

private lemma tendsto_sum_zero {ι α : Type*} (s : Finset ι) {l : Filter α} (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_le_of_norm_bound {g N : ℕ} {r : MvPolynomial (Fin g) ℂ}
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : Fin g → ℂ, ‖MvPolynomial.eval x r‖ ≤ C * (1 + ∑ k : Fin g, ‖x k‖) ^ N) :
    r.totalDegree ≤ N := by
  by_contra hlt; rw [not_le] at hlt
  let M := r.totalDegree
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le N) hlt
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [M, h0] at hM_pos
  let rM : MvPolynomial (Fin g) ℂ :=
    ∑ m ∈ r.support with (∑ k : Fin g, m k = M), MvPolynomial.monomial m (r.coeff m)
  have hrM_ne : rM ≠ 0 := by
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_max_image r.support (fun m ↦ m.sum fun _ n ↦ n)
      (MvPolynomial.support_nonempty.mpr hr_ne)
    have hm₀_M : ∑ k : Fin g, m₀ k = M := by
      rw [← Finsupp.sum_fintype m₀ (fun _ n ↦ n) (fun _ ↦ rfl)]
      exact le_antisymm (Finset.le_sup (f := fun m : Fin g →₀ ℕ ↦ m.sum fun _ n ↦ n) hm₀)
        (Finset.sup_le fun m hm ↦ hm₀_eq m hm)
    intro h0
    have hc : rM.coeff m₀ = 0 := by simp [h0]
    have hmem : m₀ ∈ r.support.filter (fun m ↦ ∑ k : Fin g, m k = M) :=
      Finset.mem_filter.mpr ⟨hm₀, hm₀_M⟩
    simp only [rM, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_ite_eq', hmem, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hm₀) hc
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_ℂ hrM_ne
  let Pv : ℂ[X] := r.eval₂ Polynomial.C (fun k ↦ Polynomial.C (v k) * Polynomial.X)
  have hPv_ev (t : ℂ) : Pv.eval t = MvPolynomial.eval (fun k ↦ t * v k) r := by
    rw [eval_eval₂_poly]; congr 2; funext k; simp; ring
  have hPv_sum : Pv = ∑ m ∈ r.support,
      Polynomial.monomial (∑ k : Fin g, m k) (r.coeff m * ∏ k : Fin g, v k ^ m k) := by
    conv_lhs => rw [show Pv = r.eval₂ _ _ from rfl, r.as_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
    simp_rw [mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  have hPv_deg : Pv.natDegree ≤ M := by
    rw [hPv_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    rw [← Finsupp.sum_fintype m (fun _ n ↦ n) (fun _ ↦ rfl)]
    exact Finset.le_sup (f := fun s : Fin g →₀ ℕ ↦ s.sum fun _ n ↦ n) hm
  have hPv_cM : Pv.coeff M = MvPolynomial.eval v rM := by
    rw [hPv_sum, ← Polynomial.lcoeff_apply, map_sum]
    dsimp only [rM]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hm : ∑ k : Fin g, m k = M
    · simp [hm, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    · simp [hm]
  have hlim_lhs : Tendsto (fun t : ℝ ↦ ‖Pv.eval (t : ℂ)‖ / t ^ M) atTop (𝓝 ‖MvPolynomial.eval v rM‖) := by
    have hdiv : ∀ᶠ t : ℝ in atTop,
        Pv.eval (t : ℂ) / (t : ℂ) ^ M =
          ∑ j ∈ Finset.range M, Pv.coeff j * ((t : ℂ) ^ (M - j))⁻¹ + Pv.coeff M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [Polynomial.eval_eq_sum_range' (n := M + 1) (Nat.lt_succ_of_le hPv_deg),
        Finset.sum_range_succ, add_div, mul_div_cancel_right₀ _ (pow_ne_zero M htC), Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ≤ M := (Finset.mem_range.mp hj).le
      have hpow : (t : ℂ) ^ M = (t : ℂ) ^ j * (t : ℂ) ^ (M - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjM]
      rw [hpow, ← div_eq_mul_inv, mul_div_assoc, div_mul_eq_div_div, div_self (pow_ne_zero j htC),
        one_div, div_eq_mul_inv]
    have hsum0 : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range M, Pv.coeff j * ((t : ℂ) ^ (M - j))⁻¹)
        atTop (𝓝 0) :=
      tendsto_sum_zero _ _ fun j hj ↦ by
        have hpos : 0 < M - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
        have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ (M - j))⁻¹) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have : (fun t : ℝ ↦ ‖((t : ℂ) ^ (M - j))⁻¹‖) =ᶠ[atTop] fun t : ℝ ↦ (t ^ (M - j))⁻¹ := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            simp [norm_inv, norm_pow, Real.norm_of_nonneg ht]
          exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpos.ne')).congr' this.symm
        simpa using hinv.const_mul (Pv.coeff j)
    have hC_lim : Tendsto (fun t : ℝ ↦ Pv.eval (t : ℂ) / (t : ℂ) ^ M) atTop (𝓝 (Pv.coeff M)) := by
      have h1 : Tendsto (fun t : ℝ ↦
          ∑ j ∈ Finset.range M, Pv.coeff j * ((t : ℂ) ^ (M - j))⁻¹ + Pv.coeff M)
          atTop (𝓝 (0 + Pv.coeff M)) := hsum0.add tendsto_const_nhds
      rw [zero_add] at h1; exact h1.congr' (Filter.EventuallyEq.symm hdiv)
    have hnorm := hC_lim.norm; rw [hPv_cM] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [norm_pow, Real.norm_of_nonneg ht]
  let C' : ℝ := C * (1 + ∑ k : Fin g, ‖v k‖) ^ N
  have hlim_rhs : Tendsto (fun t : ℝ ↦ C' * (t ^ (M - N))⁻¹) atTop (𝓝 0) := by
    have hpos : 0 < M - N := Nat.sub_pos_of_lt hlt
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpos.ne')).const_mul C'
  have hle : ∀ᶠ t : ℝ in atTop, ‖Pv.eval (t : ℂ)‖ / t ^ M ≤ C' * (t ^ (M - N))⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
    have hb := hbd (fun k ↦ (t : ℂ) * v k); rw [← hPv_ev (t : ℂ)] at hb
    have hsum_le : 1 + ∑ k : Fin g, ‖(t : ℂ) * v k‖ ≤ t * (1 + ∑ k : Fin g, ‖v k‖) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, ← Finset.mul_sum,
        mul_add, mul_one]; linarith
    have hb2 : ‖Pv.eval (t : ℂ)‖ ≤ C' * t ^ N := hb.trans <| calc
      C * (1 + ∑ k, ‖(t : ℂ) * v k‖) ^ N
          ≤ C * (t * (1 + ∑ k, ‖v k‖)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le N) hC
      _ = C' * t ^ N := by dsimp only [C']; rw [mul_pow]; ring
    have hpow : t ^ M = t ^ N * t ^ (M - N) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    calc ‖Pv.eval (t : ℂ)‖ / t ^ M
        ≤ (C' * t ^ N) / t ^ M := div_le_div_of_nonneg_right hb2 (pow_nonneg ht_pos.le M)
      _ = C' * (t ^ (M - N))⁻¹ := by
          rw [hpow, mul_div_assoc, div_mul_eq_div_div, div_self (pow_ne_zero N ht_pos.ne'), one_div]
  exact hv (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle) (norm_nonneg _)))

/-- A complex rational function `p / q` bounded by `C * (1 + ∑ ‖x_k‖)^N` off a proper Zariski
closed set `V(S)` is a polynomial `r` of total degree `≤ N`. -/
theorem exists_poly_of_rat_growth {g N : ℕ} {p q S : MvPolynomial (Fin g) ℂ}
    (hq : q ≠ 0) (hS : S ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : Fin g → ℂ, MvPolynomial.eval x S ≠ 0 →
      ‖MvPolynomial.eval x p‖ ≤ C * (1 + ∑ k : Fin g, ‖x k‖) ^ N * ‖MvPolynomial.eval x q‖) :
    ∃ r : MvPolynomial (Fin g) ℂ, p = q * r ∧ r.totalDegree ≤ N := by
  let : GCDMonoid (MvPolynomial (Fin g) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
  have hcont_w : Continuous (fun x : Fin g → ℂ ↦ C * (1 + ∑ k : Fin g, ‖x k‖) ^ N) :=
    continuous_const.mul ((continuous_const.add
      (continuous_sum_real Finset.univ _ fun k _ ↦ (continuous_apply k).norm)).pow N)
  have hbd_all := extend_le_off_zeroLocus hS (continuous_mvPoly_eval p).norm
    (hcont_w.mul (continuous_mvPoly_eval q).norm) hbd
  let d := gcd p q
  have hd_ne : d ≠ 0 := fun h0 ↦ hq (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right p q))
  obtain ⟨p₁, hp₁⟩ := gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := gcd_dvd_right p q
  have hcop : IsRelPrime p₁ q₁ := by
    intro u hup huq
    have hdu : d * u ∣ d := dvd_gcd (hp₁ ▸ mul_dvd_mul_left d hup) (hq₁ ▸ mul_dvd_mul_left d huq)
    obtain ⟨v, hv⟩ := hdu
    have huv : u * v = 1 := mul_left_cancel₀ hd_ne (by rw [mul_one, ← mul_assoc]; exact hv.symm)
    exact ⟨⟨u, v, huv, by rw [mul_comm]; exact huv⟩, rfl⟩
  have hbd₁ : ∀ x : Fin g → ℂ,
      ‖MvPolynomial.eval x p₁‖ ≤ C * (1 + ∑ k : Fin g, ‖x k‖) ^ N * ‖MvPolynomial.eval x q₁‖ := by
    refine extend_le_off_zeroLocus hd_ne (continuous_mvPoly_eval p₁).norm
      (hcont_w.mul (continuous_mvPoly_eval q₁).norm) fun x hxd ↦ ?_
    have h := hbd_all x; dsimp only [Pi.mul_apply] at h
    have hp₁' : MvPolynomial.eval x p = MvPolynomial.eval x d * MvPolynomial.eval x p₁ := by
      rw [← map_mul, ← hp₁]
    have hq₁' : MvPolynomial.eval x q = MvPolynomial.eval x d * MvPolynomial.eval x q₁ := by
      rw [← map_mul, ← hq₁]
    rw [hp₁', hq₁', norm_mul, norm_mul] at h
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr hxd)
  have hmem_vi : p₁ ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span {q₁})) := by
    intro x hx
    have hqx : MvPolynomial.eval x q₁ = 0 := hx q₁ (Ideal.subset_span (Set.mem_singleton q₁))
    have h := hbd₁ x; rw [hqx, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_vi
  obtain ⟨m, hm⟩ := hmem_vi
  obtain ⟨u, rfl⟩ := hcop.pow_left (Ideal.mem_span_singleton.mp hm) dvd_rfl
  let r : MvPolynomial (Fin g) ℂ := ↑u⁻¹ * p₁
  have hpr : p = q * r := calc
    p = d * p₁ := hp₁
    _ = (d * ↑u) * (↑u⁻¹ * p₁) := by
        rw [mul_assoc, ← mul_assoc (u : MvPolynomial (Fin g) ℂ), Units.mul_inv, one_mul]
    _ = q * r := by rw [← hq₁]
  refine ⟨r, hpr, totalDegree_le_of_norm_bound hC ?_⟩
  refine extend_le_off_zeroLocus hq (continuous_mvPoly_eval r).norm hcont_w fun x hxq ↦ ?_
  have h := hbd_all x; dsimp only [Pi.mul_apply] at h; rw [hpr, map_mul, norm_mul] at h
  exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr hxq)

end RatGrowth

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
