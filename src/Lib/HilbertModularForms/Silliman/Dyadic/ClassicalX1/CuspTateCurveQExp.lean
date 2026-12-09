module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspAnalyticQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateSeriesO
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspLaurentMatch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex Filter Topology PowerSeries

section LaurentMaps

lemma powerSeries_map_injective' {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (PowerSeries.map f : PowerSeries R →+* PowerSeries S) := by
  intro p q hpq
  ext n
  exact hf (by simpa [PowerSeries.coeff_map] using congr_arg (PowerSeries.coeff n) hpq)

lemma powerSeries_expand_injective' {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective ((PowerSeries.expand m hm : PowerSeries R →ₐ[R] PowerSeries R).toRingHom) := by
  intro p q hpq
  ext n
  have h : PowerSeries.coeff (m * n) (PowerSeries.expand m hm p) =
      PowerSeries.coeff (m * n) (PowerSeries.expand m hm q) :=
    congr_arg (PowerSeries.coeff (m * n)) hpq
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand] at h
  have hdvd : m ∣ m * n := ⟨n, rfl⟩
  simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)] at h
  exact h

/-- Map `Frac(O⟦X⟧) →+* ℂ((X))` induced by `ιK : Frac(O) →+* ℂ`. -/
noncomputable def powOToLaurentℂ {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) : FractionRing (PowerSeries O) →+* LaurentSeries ℂ :=
  let φ : PowerSeries O →+* LaurentSeries ℂ :=
    (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (PowerSeries.map (ιK.comp (algebraMap O (FractionRing O))))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (powerSeries_map_injective'
        (ιK.injective.comp (IsFractionRing.injective O (FractionRing O))))
  IsFractionRing.lift hφ

@[simp]
lemma powOToLaurentℂ_algebraMap {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) (p : PowerSeries O) :
    powOToLaurentℂ ιK (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) p) =
      (p.map (ιK.comp (algebraMap O (FractionRing O))) : LaurentSeries ℂ) := by
  let φ : PowerSeries O →+* LaurentSeries ℂ :=
    (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (PowerSeries.map (ιK.comp (algebraMap O (FractionRing O))))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (powerSeries_map_injective'
        (ιK.injective.comp (IsFractionRing.injective O (FractionRing O))))
  change IsFractionRing.lift hφ (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Substitution `q ↦ q^m` on `ℂ((q))`. -/
noncomputable def expandLaurent (m : ℕ) (hm : m ≠ 0) :
    LaurentSeries ℂ →+* LaurentSeries ℂ :=
  let ψ : PowerSeries ℂ →+* LaurentSeries ℂ :=
    (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (PowerSeries.expand m hm : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ).toRingHom
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (powerSeries_expand_injective' hm)
  IsFractionRing.lift hψ

@[simp]
lemma expandLaurent_powerSeries {m : ℕ} (hm : m ≠ 0) (p : PowerSeries ℂ) :
    expandLaurent m hm (p : LaurentSeries ℂ) =
      ((PowerSeries.expand m hm p : PowerSeries ℂ) : LaurentSeries ℂ) := by
  let ψ : PowerSeries ℂ →+* LaurentSeries ℂ :=
    (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (PowerSeries.expand m hm : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ).toRingHom
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp
      (powerSeries_expand_injective' hm)
  change IsFractionRing.lift hψ (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

lemma coeff_sum_range_C_mul_X_pow {R : Type*} [CommRing R] {e : ℕ} (he : e ≠ 0)
    (c : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (∑ i ∈ Finset.range (m + 1), PowerSeries.C (c i) * (PowerSeries.X ^ e) ^ i) =
      if e ∣ m then c (m / e) else 0 := by
  rw [map_sum]
  simp only [← pow_mul, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hdiv
  · obtain ⟨q, hmq⟩ := hdiv
    rw [hmq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero he), Finset.sum_eq_single q]
    · simp
    · intro i _ hiq
      simp [show ¬ e * q = e * i from fun h ↦ hiq (mul_left_cancel₀ he h.symm)]
    · intro hq
      have hq_lt : q < e * q + 1 := by have : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he; nlinarith
      exact False.elim (hq (Finset.mem_range.mpr hq_lt))
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show ¬ m = e * i from fun h ↦ hdiv ⟨i, h⟩]

lemma coeff_powSubstRingHom (R : Type) [CommRing R] {e : ℕ} (he : e ≠ 0)
    (p : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff m (powSubstRingHom R he p) =
      if e ∣ m then ((PowerSeries.coeff (m / e) p : ℤ) : R) else 0 := by
  let tr : Polynomial ℤ := p.trunc (m + 1)
  have hdvd : PowerSeries.X ^ (m + 1) ∣ p - (tr : PowerSeries ℤ) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    simp [tr, PowerSeries.coeff_trunc, hd]
  obtain ⟨r, hr⟩ := hdvd
  have hp : p = (tr : PowerSeries ℤ) + PowerSeries.X ^ (m + 1) * r := by
    rw [← hr, add_sub_cancel]
  have hrem : PowerSeries.coeff m (powSubstRingHom R he (PowerSeries.X ^ (m + 1) * r)) = 0 := by
    rw [map_mul, map_pow]
    have hX : powSubstRingHom R he PowerSeries.X = PowerSeries.X ^ e :=
      PowerSeries.substAlgHom_X (PowerSeries.HasSubst.X_pow he)
    rw [hX, ← pow_mul]
    have hlt : m < e * (m + 1) := by have : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he; nlinarith
    obtain ⟨s, hs⟩ := dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ e * (m + 1)))
      (powSubstRingHom R he r)
    rw [hs, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> [omega; rfl]
  have hdeg : tr.natDegree < m + 1 := by
    by_cases h0 : tr = 0
    · simp [h0]
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
      intro d hd
      simp [tr, PowerSeries.coeff_trunc, Nat.not_lt.mpr hd]
  have htr : powSubstRingHom R he (tr : PowerSeries ℤ) =
      ∑ i ∈ Finset.range (m + 1),
        PowerSeries.C ((PowerSeries.coeff i p : ℤ) : R) * (PowerSeries.X ^ e) ^ i := by
    simp only [powSubstRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.substAlgHom_coe, Polynomial.aeval_def]
    rw [Polynomial.eval₂_eq_sum_range]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hdeg)) ?_).trans
      (Finset.sum_congr rfl ?_)
    · intro i hi hni
      have hle : tr.natDegree < i := by
        have := Finset.mem_range.mp hi
        have := mt Finset.mem_range.mpr hni
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hle, map_zero, zero_mul]
    · intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      simp only [tr, PowerSeries.coeff_trunc, hi', ↓reduceIte, eq_intCast,
        ← map_intCast (PowerSeries.C : R →+* PowerSeries R)]
  nth_rw 1 [hp]
  rw [map_add, map_add, hrem, add_zero, htr]
  exact coeff_sum_range_C_mul_X_pow he (fun i ↦ ((PowerSeries.coeff i p : ℤ) : R)) m

lemma powSubstRingHom_map {O : Type} [CommRing O] {e : ℕ} (he : e ≠ 0)
    (f : O →+* ℂ) (p : PowerSeries ℤ) :
    (powSubstRingHom O he p).map f = powSubstRingHom ℂ he p := by
  ext m
  rw [PowerSeries.coeff_map, coeff_powSubstRingHom O he, coeff_powSubstRingHom ℂ he]
  split_ifs <;> simp

end LaurentMaps

section DivisorSumAnalytic

lemma divisorSumTerm_analyticOnNhd (k e n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦
      ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ) * (w ^ e) ^ n)
      (Metric.ball (0 : ℂ) 1) := by
  intro w _
  exact analyticAt_const.mul ((analyticAt_id.pow e).pow n)

lemma divisorSumAt_eq_tsum (k : ℕ) {q : ℂ} (_hq : ‖q‖ < 1) :
    TauCeti.divisorSumAt k q =
      ∑' n : ℕ, ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ) * q ^ n := by
  rw [TauCeti.divisorSumAt_def]
  exact tsum_congr fun n ↦ by rw [TauCeti.coeff_divisorSumSeries]

lemma divisorSumAt_pow_analyticOnNhd (k : ℕ) {e : ℕ} (he : e ≠ 0) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ TauCeti.divisorSumAt k (w ^ e)) (Metric.ball (0 : ℂ) 1) := by
  have hts : AnalyticOnNhd ℂ (fun w : ℂ ↦
      ∑' n : ℕ, ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ) * (w ^ e) ^ n)
      (Metric.ball (0 : ℂ) 1) := by
    refine analyticOnNhd_tsum_of_bound
      (fun n ↦ (divisorSumTerm_analyticOnNhd k e n).differentiableOn) ?_
    intro ρ hρ0 hρ1
    have hsum := (TauCeti.summable_divisorSumSeries k (q := (ρ : ℂ))
      (by simpa [Complex.norm_real, abs_of_pos hρ0] using hρ1)).norm
    refine ⟨fun n ↦ ‖(((ArithmeticFunction.sigma k n : ℕ) : ℤ) : ℂ) * (ρ : ℂ) ^ n‖,
      hsum, fun n w hw ↦ ?_⟩
    dsimp only
    rw [TauCeti.coeff_divisorSumSeries, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow]
    have hwe : ‖w‖ ^ e ≤ ρ := by
      calc ‖w‖ ^ e ≤ ‖w‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg w) (hw.trans hρ1).le
            (Nat.one_le_iff_ne_zero.mpr he)
        _ = ‖w‖ := pow_one _
        _ ≤ ρ := hw.le
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [Complex.norm_real, Real.norm_of_nonneg hρ0.le] using
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg w) e) hwe n
  intro w hw
  refine (hts w hw).congr (Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun y hy ↦ ?_)
  rw [dist_zero_right] at hy
  exact (divisorSumAt_eq_tsum k (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy he)).symm

lemma taylorSeriesAtZero_divisorSumAt_pow (k : ℕ) {e : ℕ} (he : e ≠ 0) :
    taylorSeriesAtZero (fun w : ℂ ↦ TauCeti.divisorSumAt k (w ^ e)) =
      powSubstRingHom ℂ he (TauCeti.divisorSumSeries k) := by
  let F_n : ℕ → ℂ → ℂ := fun n w ↦
    ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ) * (w ^ e) ^ n
  let g : ℕ → PowerSeries ℂ := fun n ↦
    PowerSeries.C ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ) *
      (PowerSeries.X ^ e) ^ n
  have hAn : AnalyticOnNhd ℂ (fun w : ℂ ↦ TauCeti.divisorSumAt k (w ^ e)) (Metric.ball (0 : ℂ) 1) :=
    divisorSumAt_pow_analyticOnNhd k he
  have hFn_an : ∀ n, AnalyticAt ℂ (F_n n) 0 ∧ taylorSeriesAtZero (F_n n) = g n := by
    intro n
    refine ⟨divisorSumTerm_analyticOnNhd k e n 0 (Metric.mem_ball_self zero_lt_one), ?_⟩
    have h1 := taylorSeriesAtZero_pow (n := e) analyticAt_id
    have h2 := taylorSeriesAtZero_pow (n := n) (analyticAt_id.pow e)
    rw [show F_n n = (fun _ ↦ ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ)) *
        ((id ^ e : ℂ → ℂ) ^ n) from rfl,
      taylorSeriesAtZero_mul analyticAt_const ((analyticAt_id.pow e).pow n),
      taylorSeriesAtZero_const]
    exact congrArg (_ * ·) (h2.trans (by
      rw [show (id ^ e : ℂ → ℂ) = fun w ↦ id w ^ e from rfl, h1,
        show (id : ℂ → ℂ) = fun w ↦ w from rfl, taylorSeriesAtZero_id]))
  have hbound : ∀ M : ℕ, ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < (1 / 2 : ℝ) →
      ‖TauCeti.divisorSumAt k (w ^ e) - ∑ n ∈ Finset.range M, F_n n w‖ ≤ C * ‖w‖ ^ M := by
    intro M
    have hsum12 := (TauCeti.summable_divisorSumSeries k (q := (1 / 2 : ℂ)) (by norm_num)).norm
    have hshift : Summable (fun j ↦ (2 : ℝ) ^ M *
        ‖(((ArithmeticFunction.sigma k (j + M) : ℕ) : ℤ) : ℂ) *
          ((1 / 2 : ℂ)) ^ (j + M)‖) :=
      (hsum12.comp_injective (add_left_injective M)).mul_left _
    refine ⟨∑' j : ℕ, (2 : ℝ) ^ M *
        ‖(((ArithmeticFunction.sigma k (j + M) : ℕ) : ℤ) : ℂ) *
          ((1 / 2 : ℂ)) ^ (j + M)‖, fun w hw ↦ ?_⟩
    have hw_pow : ‖w ^ e‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) (hw.trans (by norm_num)) he
    rw [divisorSumAt_eq_tsum k hw_pow]
    have hsum_w : Summable (fun n ↦ F_n n w) :=
      (TauCeti.summable_divisorSumSeries k (q := w ^ e) hw_pow).congr
        fun n ↦ by simp [F_n, TauCeti.coeff_divisorSumSeries]
    rw [← hsum_w.sum_add_tsum_nat_add M, add_sub_cancel_left]
    have hsum_tail : Summable (fun j ↦ ‖F_n (j + M) w‖) :=
      (hsum_w.comp_injective (add_left_injective M)).norm
    calc ‖∑' j : ℕ, F_n (j + M) w‖
        ≤ ∑' j : ℕ, ‖F_n (j + M) w‖ := norm_tsum_le_tsum_norm hsum_tail
      _ ≤ ∑' j : ℕ, (2 : ℝ) ^ M *
            ‖(((ArithmeticFunction.sigma k (j + M) : ℕ) : ℤ) : ℂ) *
              ((1 / 2 : ℂ)) ^ (j + M)‖ * ‖w‖ ^ M := by
          refine hsum_tail.tsum_le_tsum (fun j ↦ ?_) (hshift.mul_right _)
          simp only [F_n, TauCeti.coeff_divisorSumSeries, norm_mul, norm_pow, ← pow_mul]
          have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
          have hpow_le : j + M ≤ e * (j + M) := by nlinarith
          have hexp : ‖w‖ ^ (e * (j + M)) = ‖w‖ ^ M * ‖w‖ ^ (e * (j + M) - M) := by
            rw [← pow_add]; congr 1; omega
          have hpow_half : ‖w‖ ^ (e * (j + M) - M) ≤ (1 / 2 : ℝ) ^ j := by
            calc ‖w‖ ^ (e * (j + M) - M)
                ≤ (1 / 2 : ℝ) ^ (e * (j + M) - M) := pow_le_pow_left₀ (norm_nonneg w) hw.le _
              _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have htwo : (2 : ℝ) ^ M * ((1 / 2 : ℝ) ^ (j + M)) = (1 / 2 : ℝ) ^ j := by
            rw [pow_add, mul_comm ((2 : ℝ) ^ M), mul_assoc, ← mul_pow]; norm_num
          have hnorm12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
          rw [hexp, hnorm12]
          calc ‖((ArithmeticFunction.sigma k (j + M) : ℕ) : ℂ)‖ * (‖w‖ ^ M * ‖w‖ ^ (e * (j + M) - M))
              ≤ ‖((ArithmeticFunction.sigma k (j + M) : ℕ) : ℂ)‖ * (‖w‖ ^ M * (1 / 2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_half (pow_nonneg (norm_nonneg w) M))
                  (norm_nonneg _)
            _ = 2 ^ M * (‖((ArithmeticFunction.sigma k (j + M) : ℕ) : ℂ)‖ * (1 / 2 : ℝ) ^ (j + M)) *
                  ‖w‖ ^ M := by rw [← htwo]; ring
      _ = (∑' j : ℕ, (2 : ℝ) ^ M *
            ‖(((ArithmeticFunction.sigma k (j + M) : ℕ) : ℤ) : ℂ) *
              ((1 / 2 : ℂ)) ^ (j + M)‖) * ‖w‖ ^ M := tsum_mul_right
  rw [taylorSeriesAtZero_tsum_eq_mkOneSidedSum (by norm_num : (0 : ℝ) < 1 / 2) hFn_an
    (hAn 0 (Metric.mem_ball_self zero_lt_one)) hbound]
  ext m
  change PowerSeries.coeff m (mkOneSidedSum g) =
    PowerSeries.coeff m (powSubstRingHom ℂ he (TauCeti.divisorSumSeries k))
  dsimp only [mkOneSidedSum]
  rw [PowerSeries.coeff_mk, coeff_powSubstRingHom ℂ he, ← map_sum]
  exact coeff_sum_range_C_mul_X_pow he
    (fun n ↦ ((PowerSeries.coeff n (TauCeti.divisorSumSeries k) : ℤ) : ℂ)) m

end DivisorSumAnalytic

section TateCurveQExp

private lemma taylorSeriesAtZero_const_mul {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    taylorSeriesAtZero (fun w ↦ c * f w) = PowerSeries.C c * taylorSeriesAtZero f := by
  have hmul : (fun w ↦ c * f w) = (fun _ ↦ c) * f := rfl
  rw [hmul, taylorSeriesAtZero_mul analyticAt_const hf, taylorSeriesAtZero_const]

lemma tateCurvePowO_a4_qExp {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) {h m e : ℕ} (hh : 0 < h) (hm : m ≠ 0) (he : e ≠ 0) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((m * h : ℕ) : ℝ)
        (fun z : _root_.UpperHalfPlane ↦
          (-5 : ℂ) * TauCeti.divisorSumAt 3 (Function.Periodic.qParam (h : ℝ) z ^ e)) =
      expandLaurent m hm (powOToLaurentℂ ιK
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateCurvePowO O he).a₄)) := by
  have hAn : AnalyticOnNhd ℂ (fun w : ℂ ↦ (-5 : ℂ) * TauCeti.divisorSumAt 3 (w ^ e))
      (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 3 he)
  rw [laurentQExpansion_eq_expand_of_analyticOnNhd hh hm hAn (fun z ↦ rfl),
    taylorSeriesAtZero_const_mul (divisorSumAt_pow_analyticOnNhd 3 he 0 (Metric.mem_ball_self zero_lt_one)),
    taylorSeriesAtZero_divisorSumAt_pow 3 he]
  simp only [tateCurvePowO, WeierstrassCurve.map_a₄, powOToLaurentℂ_algebraMap,
    expandLaurent_powerSeries, powSubstRingHom_map]
  congr 2
  rw [TauCeti.tateCurve_a₄]
  ext n
  simp only [PowerSeries.coeff_C_mul, coeff_powSubstRingHom ℂ he]
  split_ifs <;> simp

lemma tateCurvePowO_a6_qExp {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) {h m e : ℕ} (hh : 0 < h) (hm : m ≠ 0) (he : e ≠ 0) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((m * h : ℕ) : ℝ)
        (fun z : _root_.UpperHalfPlane ↦ (12 : ℂ)⁻¹ *
          ((-5 : ℂ) * TauCeti.divisorSumAt 3 (Function.Periodic.qParam (h : ℝ) z ^ e) -
            (7 : ℂ) * TauCeti.divisorSumAt 5 (Function.Periodic.qParam (h : ℝ) z ^ e))) =
      expandLaurent m hm (powOToLaurentℂ ιK
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateCurvePowO O he).a₆)) := by
  let f3 : ℂ → ℂ := fun w ↦ (-5 : ℂ) * TauCeti.divisorSumAt 3 (w ^ e)
  let f5 : ℂ → ℂ := fun w ↦ (7 : ℂ) * TauCeti.divisorSumAt 5 (w ^ e)
  have hf3 : AnalyticOnNhd ℂ f3 (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 3 he)
  have hf5 : AnalyticOnNhd ℂ f5 (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 5 he)
  have hAn : AnalyticOnNhd ℂ (fun w : ℂ ↦ (12 : ℂ)⁻¹ * (f3 w - f5 w)) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hf3.sub hf5)
  rw [laurentQExpansion_eq_expand_of_analyticOnNhd hh hm hAn (fun z ↦ rfl)]
  have h12_ne : (12 : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have h0' : algebraMap ℂ (LaurentSeries ℂ) 12 = 0 := by simpa [map_ofNat] using h0
    exact (by norm_num : (12 : ℂ) ≠ 0) ((algebraMap ℂ (LaurentSeries ℂ)).injective
      (h0'.trans (map_zero _).symm))
  refine mul_left_cancel₀ h12_ne ?_
  rw [powOToLaurentℂ_algebraMap, expandLaurent_powerSeries]
  have h12_ts : (12 : PowerSeries ℂ) * taylorSeriesAtZero (fun w : ℂ ↦ (12 : ℂ)⁻¹ * (f3 w - f5 w)) =
      powSubstRingHom ℂ he (12 * TauCeti.tateCurve.a₆) := by
    rw [show (fun w : ℂ ↦ (12 : ℂ)⁻¹ * (f3 w - f5 w)) = (fun w ↦ (12 : ℂ)⁻¹ * (f3 - f5) w) from rfl,
      taylorSeriesAtZero_const_mul ((hf3.sub hf5) 0 (Metric.mem_ball_self zero_lt_one)),
      taylorSeriesAtZero_sub (hf3 0 (Metric.mem_ball_self zero_lt_one))
        (hf5 0 (Metric.mem_ball_self zero_lt_one)),
      taylorSeriesAtZero_const_mul (divisorSumAt_pow_analyticOnNhd 3 he 0 (Metric.mem_ball_self zero_lt_one)),
      taylorSeriesAtZero_const_mul (divisorSumAt_pow_analyticOnNhd 5 he 0 (Metric.mem_ball_self zero_lt_one)),
      taylorSeriesAtZero_divisorSumAt_pow 3 he, taylorSeriesAtZero_divisorSumAt_pow 5 he,
      ← mul_assoc]
    have h12c : (12 : PowerSeries ℂ) * PowerSeries.C (12 : ℂ)⁻¹ = 1 := by
      rw [show (12 : PowerSeries ℂ) = PowerSeries.C 12 from by simp [map_ofNat], ← map_mul]
      norm_num
    have hC5 : powSubstRingHom ℂ he 5 = PowerSeries.C 5 := by
      rw [map_ofNat, ← map_ofNat PowerSeries.C 5]
    have hC7 : powSubstRingHom ℂ he 7 = PowerSeries.C 7 := by
      rw [map_ofNat, ← map_ofNat PowerSeries.C 7]
    rw [h12c, one_mul, TauCeti.twelve_mul_tateCurve_a₆]
    simp only [map_neg, map_add, map_mul, hC5, hC7]
    ring
  have h12_ps : (12 : PowerSeries ℂ) * PowerSeries.expand m hm
      (taylorSeriesAtZero (fun w : ℂ ↦ (12 : ℂ)⁻¹ * (f3 w - f5 w))) =
      PowerSeries.expand m hm (powSubstRingHom ℂ he (12 * TauCeti.tateCurve.a₆)) := by
    rw [← map_ofNat (PowerSeries.expand m hm) 12, ← map_mul, h12_ts]
  have h12L : (12 : LaurentSeries ℂ) = ((12 : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_ofNat]
    exact (map_natCast (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) 12).symm
  have hmul_L (a b : PowerSeries ℂ) : (a : LaurentSeries ℂ) * (b : LaurentSeries ℂ) =
      ((a * b : PowerSeries ℂ) : LaurentSeries ℂ) := by
    change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) a *
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) b =
      algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (a * b)
    exact (map_mul _ a b).symm
  have hLHS : (12 : LaurentSeries ℂ) *
      ((PowerSeries.expand m hm (taylorSeriesAtZero (fun w : ℂ ↦ (12 : ℂ)⁻¹ * (f3 w - f5 w))) :
        PowerSeries ℂ) : LaurentSeries ℂ) =
      ((PowerSeries.expand m hm (powSubstRingHom ℂ he (12 * TauCeti.tateCurve.a₆)) :
        PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [h12L, hmul_L, h12_ps]
  have hRHS : (12 : LaurentSeries ℂ) *
      ((PowerSeries.expand m hm (((tateCurvePowO O he).a₆).map
        (ιK.comp (algebraMap O (FractionRing O)))) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((PowerSeries.expand m hm (powSubstRingHom ℂ he (12 * TauCeti.tateCurve.a₆)) :
        PowerSeries ℂ) : LaurentSeries ℂ) := by
    simp only [tateCurvePowO, WeierstrassCurve.map_a₆]
    rw [h12L, hmul_L, ← map_ofNat (PowerSeries.expand m hm) 12, ← map_mul,
      ← map_ofNat (PowerSeries.map (ιK.comp (algebraMap O (FractionRing O)))) 12, ← map_mul,
      ← map_ofNat (powSubstRingHom O he) 12, ← map_mul, powSubstRingHom_map]
  exact hLHS.trans hRHS.symm

end TateCurveQExp

end Lib.HilbertModularForms.Geometry.Classical.X1
