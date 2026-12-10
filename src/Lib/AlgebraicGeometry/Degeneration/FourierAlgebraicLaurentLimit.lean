module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Inverse-Limit Universal Property and Uniformizer Inversion for `LaurentAway`

Proves `isSMulRegular_unitTorusIntToTrunc_of_norm_eq_one`,
`eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero`,
`existsUnique_toLaurentAwayBall_of_compat`, and `laurentAway_invert_uniformizer`.
-/

@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.MvPowerSeries
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section LaurentAwayLimitUniv

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]

/-- Multiplication by `unitTorusIntToTrunc hϖ n h` is regular when `‖h.1‖ = 1`. -/
lemma isSMulRegular_unitTorusIntToTrunc_of_norm_eq_one {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    (n : ℕ) {h : UnitTorusInt V E g} (hh : ‖h.1‖ = 1) :
    IsSMulRegular (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
      (unitTorusIntToTrunc hϖ n h) := by
  intro a b hab
  obtain ⟨f, hf⟩ := unitTorusIntToTrunc_surjective (V := V) (E := E) hϖ (g := g) n (a - b)
  have h0 : unitTorusIntToTrunc hϖ n (h * f) = 0 := by
    dsimp only at hab; rw [map_mul, hf, mul_sub]
    change unitTorusIntToTrunc hϖ n h • a - unitTorusIntToTrunc hϖ n h • b = 0; rw [hab, sub_self]
  have hn : ‖f.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have h1 := (unitTorusIntToTrunc_eq_zero_iff hϖ n (h * f)).mp h0
    have heq := norm_pow_mul_unitTorusInt_eq hϖ hh 1 f; rw [pow_one] at heq; exact heq ▸ h1
  exact sub_eq_zero.mp (by rw [← hf]; exact (unitTorusIntToTrunc_eq_zero_iff hϖ n f).mpr hn)

private lemma norm_algebraMap_tate_le {g : ℕ}
    (a : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    ‖algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) a‖ ≤ ‖a‖ := by
  refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
  have hcoe : ((algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) a :
      _root_.MvPowerSeries (Fin 1) _)) = _root_.MvPowerSeries.C a := rfl
  rw [hcoe, _root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  split_ifs; exact le_rfl; simp [norm_nonneg]

private noncomputable def tateX0 {g : ℕ} : TateSub V E g :=
  ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X (fun _ : Fin 1 ↦ 1) 0⟩

private lemma norm_tateX0_le_one {g : ℕ} : ‖(tateX0 : TateSub V E g)‖ ≤ 1 := by
  refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
  simp only [tateX0, _root_.MvPowerSeries.coeff_X, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  split_ifs <;> simp

private lemma tate_coeff_C_mul_X_pow {g : ℕ}
    (a : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (j k : ℕ) :
    (_root_.MvPowerSeries.C a * (_root_.MvPowerSeries.X (0 : Fin 1)) ^ j).coeff (Finsupp.single 0 k) =
      if j = k then a else 0 := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, mul_one, _root_.MvPowerSeries.coeff_C]
    simp [Finsupp.single_eq_zero, eq_comm]
  | succ j ih =>
    rw [pow_succ', mul_left_comm]
    rcases k with _ | k
    · rw [Finsupp.single_zero, _root_.MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero,
        Finset.sum_singleton, _root_.MvPowerSeries.coeff_X,
        ite_eq_right (fun h ↦ absurd (congrArg (· (0 : Fin 1)) h) (by simp)), zero_mul]
      simp
    · have hX : (_root_.MvPowerSeries.X (0 : Fin 1) * (_root_.MvPowerSeries.C a *
          (_root_.MvPowerSeries.X (0 : Fin 1)) ^ j)).coeff (Finsupp.single 0 (k + 1)) =
          (_root_.MvPowerSeries.C a * (_root_.MvPowerSeries.X (0 : Fin 1)) ^ j).coeff (Finsupp.single 0 k) := by
        rw [_root_.MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single 0 1, Finsupp.single 0 k)]
        · rw [_root_.MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul]
        · intro p hp hne; rw [_root_.MvPowerSeries.coeff_X]; split_ifs with h1
          · exfalso; apply hne; rw [Prod.ext_iff]; refine ⟨h1, ?_⟩
            rw [Finset.mem_antidiagonal, h1] at hp
            have h0 := congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) hp
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
            exact Finsupp.ext fun i ↦ by
              rw [show i = 0 from Subsingleton.elim i 0]; simp only [Finsupp.single_eq_same]; omega
          · simp
        · intro hab; exfalso; apply hab; rw [Finset.mem_antidiagonal, ← Finsupp.single_add, add_comm]
      rw [hX, ih k]
      simp

private lemma norm_pow_le_of_le {R : Type*} [SeminormedRing R] {r : ℝ} (hr : 0 ≤ r) {a : R}
    (ha : ‖a‖ ≤ r) : ∀ {n : ℕ}, 0 < n → ‖a ^ n‖ ≤ r ^ n
  | 0, hn => absurd hn (lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ =>
    calc ‖a ^ (n + 2)‖ = ‖a ^ (n + 1) * a‖ := by rw [pow_succ]
      _ ≤ ‖a ^ (n + 1)‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ r ^ (n + 1) * r := mul_le_mul (norm_pow_le_of_le hr ha (Nat.succ_pos n)) ha (norm_nonneg _) (pow_nonneg hr _)
      _ = r ^ (n + 2) := (pow_succ r (n + 1)).symm

private lemma norm_le_of_laurentAwayBallToTrunc_eq_zero {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    (n : ℕ) {h : UnitTorusInt V E g} (hh : ‖h.1‖ = 1) {x : LaurentAwayBall h}
    (hx : laurentAwayBallToTrunc hϖ n h x = 0) : ‖x.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  classical
  obtain ⟨F, hxF, hF⟩ := exists_tateBall_lift x
  have hmkx : x = ⟨Ideal.Quotient.mk _ F, (Ideal.Quotient.norm_mk_le_norm _ _).trans hF⟩ := Subtype.ext hxF.symm
  rw [hmkx, laurentAwayBallToTrunc_mk hϖ n h F hF] at hx
  let S := tateFinSupp n F
  let N := S.sup id + 1
  let A := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)
  let M := MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))
  let t := unitTorusIntToTrunc hϖ n h
  let invH : Localization.Away t := IsLocalization.Away.invSelf t
  let c (k : ℕ) : UnitTorusInt V E g :=
    ⟨F.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le F (Finsupp.single 0 k)).trans hF⟩
  have hk_lt {k : ℕ} (hk : k ∈ S) : k < N :=
    lt_of_le_of_lt (Finset.le_sup (f := id) hk) (Nat.lt_succ_self _)
  have hsum0 : algebraMap M (Localization.Away t)
      (unitTorusIntToTrunc hϖ n (∑ k ∈ S, h ^ (N - k) * c k)) = 0 := by
    have hmul := congrArg (algebraMap M (Localization.Away t) t ^ N * ·) hx
    rw [mul_zero] at hmul
    rw [← hmul, tateToTrunc, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ N := (hk_lt hk).le
    have hpow : algebraMap M (Localization.Away t) t ^ N * invH ^ k =
        algebraMap M (Localization.Away t) t ^ (N - k) := by
      nth_rw 1 [← Nat.sub_add_cancel hkn]
      rw [pow_add (algebraMap M (Localization.Away t) t), mul_assoc, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [map_mul (unitTorusIntToTrunc hϖ n), map_pow (unitTorusIntToTrunc hϖ n),
      map_mul (algebraMap M (Localization.Away t)), map_pow (algebraMap M (Localization.Away t))]
    change algebraMap M (Localization.Away t) t ^ (N - k) *
        algebraMap M (Localization.Away t) (unitTorusIntToTrunc hϖ n (c k)) =
      algebraMap M (Localization.Away t) t ^ N *
        (algebraMap M (Localization.Away t) (unitTorusIntToTrunc hϖ n (c k)) * invH ^ k)
    rw [mul_left_comm, hpow, mul_comm]
  have hreg := isSMulRegular_unitTorusIntToTrunc_of_norm_eq_one hϖ n hh
  have hinj : Function.Injective (algebraMap M (Localization.Away t)) :=
    @IsLocalization.injective M _ (Submonoid.powers t) (Localization.Away t) _ _ _ (by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_iff_right.mpr fun z hz ↦
        (hreg.pow k) (by simpa [smul_eq_mul, mul_comm] using hz))
  have hsum_norm : ‖(∑ k ∈ S, h ^ (N - k) * c k).1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (unitTorusIntToTrunc_eq_zero_iff hϖ n _).mp (hinj (hsum0.trans (map_zero _).symm))
  let F_main : TateSub V E g := ∑ k ∈ S, algebraMap A (TateSub V E g) (c k).1 * tateX0 ^ k
  let F_tail : TateSub V E g := F - F_main
  have htail_norm : ‖F_tail‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    refine _root_.MvPowerSeries.norm_le_iff.mpr fun t' ↦ ?_
    rw [show t' = Finsupp.single 0 (t' 0) from Finsupp.ext fun i ↦ by fin_cases i; simp]
    simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    let k := t' 0
    have hF_main_coeff : F_main.1.coeff (Finsupp.single 0 k) =
        if k ∈ S then F.1.coeff (Finsupp.single 0 k) else 0 := by
      have hcoe : (F_main : _root_.MvPowerSeries (Fin 1) A) =
          ∑ j ∈ S, _root_.MvPowerSeries.C (c j).1 * (_root_.MvPowerSeries.X 0) ^ j := by
        dsimp [F_main]; push_cast; rfl
      rw [hcoe, map_sum]
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem k hk]
        · rw [tate_coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro j _ hjk; rw [tate_coeff_C_mul_X_pow, ite_eq_right hjk]
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [tate_coeff_C_mul_X_pow, ite_eq_right (by intro e; subst e; exact hk hj)]
    change ‖F.1.coeff (Finsupp.single 0 k) - F_main.1.coeff (Finsupp.single 0 k)‖ ≤ _
    rw [hF_main_coeff]
    split_ifs with hk
    · simp
    · rw [sub_zero]
      have hlt : ‖F.1.coeff (Finsupp.single 0 k)‖ < (1 / 2 : ℝ) ^ (n + 1) := by
        by_contra! hge; exact hk ((tateFinSupp_mem_iff n F k).mp hge)
      exact hlt.le
  let mk := Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ h.1))
  let h_mk : LaurentAway h := mk (algebraMap A (TateSub V E g) h.1)
  let X0_mk : LaurentAway h := mk tateX0
  have hhX : h_mk * X0_mk = 1 :=
    TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := (Fin.elim0 : Fin 0 → A))
      (g := fun _ : Fin 1 ↦ h.1) 0
  have hF_split : x.1 = mk F_main + mk F_tail := by
    rw [← hxF, ← map_add, add_sub_cancel]
  have hmain_mul : h_mk ^ N * mk F_main =
      mk (algebraMap A (TateSub V E g) (∑ k ∈ S, h ^ (N - k) * c k).1) := by
    have hsum_val : (∑ k ∈ S, h ^ (N - k) * c k).1 = ∑ k ∈ S, h.1 ^ (N - k) * (c k).1 := by
      push_cast; rfl
    rw [hsum_val, map_sum, map_sum]
    dsimp [F_main]; push_cast; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ N := (hk_lt hk).le
    rw [map_mul, map_pow, map_mul, map_pow,
      show mk (algebraMap A (TateSub V E g) h.1) = h_mk from rfl, show mk tateX0 = X0_mk from rfl,
      mul_left_comm (h_mk ^ N)]
    nth_rw 1 [← Nat.sub_add_cancel hkn]
    rw [pow_add, mul_assoc, ← mul_pow, hhX, one_pow, mul_one, mul_comm]
  have hmain_norm : ‖h_mk ^ N * mk F_main‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hmain_mul]
    exact (Ideal.Quotient.norm_mk_le_norm _ _).trans ((norm_algebraMap_tate_le _).trans hsum_norm)
  have htail_norm' : ‖h_mk ^ N * mk F_tail‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have hh_le : ‖h_mk‖ ≤ 1 :=
      (Ideal.Quotient.norm_mk_le_norm _ _).trans ((norm_algebraMap_tate_le _).trans h.2)
    have hpow_le : ‖h_mk ^ N‖ ≤ 1 := by simpa using norm_pow_le_of_le zero_le_one hh_le (Nat.succ_pos _)
    exact (norm_mul_le _ _).trans ((mul_le_mul hpow_le
      ((Ideal.Quotient.norm_mk_le_norm _ _).trans htail_norm) (norm_nonneg _) zero_le_one).trans (by simp))
  have hprod_norm : ‖h_mk ^ N * x.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hF_split, mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmain_norm htail_norm')
  have hX0_le : ‖X0_mk‖ ≤ 1 := (Ideal.Quotient.norm_mk_le_norm _ _).trans norm_tateX0_le_one
  have hX0_pow_le : ‖X0_mk ^ N‖ ≤ 1 := by simpa using norm_pow_le_of_le zero_le_one hX0_le (Nat.succ_pos _)
  have hx_eq : x.1 = X0_mk ^ N * (h_mk ^ N * x.1) := by
    rw [← mul_assoc, ← mul_pow, mul_comm X0_mk h_mk, hhX, one_pow, one_mul]
  rw [hx_eq]
  exact (norm_mul_le _ _).trans ((mul_le_mul hX0_pow_le hprod_norm (norm_nonneg _) zero_le_one).trans
    (by simp))

/-- Injectivity of the compatible system of reductions on `LaurentAwayBall h`. -/
theorem eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {h : UnitTorusInt V E g} {x : LaurentAwayBall h}
    (hx : ∀ n : ℕ, laurentAwayBallToTrunc hϖ n h x = 0) : x = 0 := by
  by_cases hlt : ‖h.1‖ < 1
  · have := laurentAway_subsingleton_of_norm_lt_one hlt
    exact Subtype.ext (Subsingleton.elim x.1 0)
  · have hh : ‖h.1‖ = 1 := le_antisymm h.2 (not_lt.mp hlt)
    have hn0 : ‖x.1‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      exact (norm_le_of_laurentAwayBallToTrunc_eq_zero hϖ n hh (hx n)).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans (by linarith))
    exact Subtype.ext (laurentAway_eq_zero_of_norm_eq_zero hn0)

private lemma laurentAwayBallToTrunc_algebraMap {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h u : UnitTorusInt V E g)
    (hm : Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
        (algebraMap _ (TateSub V E g) u.1) ∈ LaurentAwayBall h :=
      (Ideal.Quotient.norm_mk_le_norm _ _).trans ((norm_algebraMap_tate_le _).trans u.2)) :
    laurentAwayBallToTrunc hϖ n h ⟨Ideal.Quotient.mk _ (algebraMap _ (TateSub V E g) u.1), hm⟩ =
      algebraMap _ _ (unitTorusIntToTrunc hϖ n u) := by
  have h1 : ‖algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) u.1‖ ≤ 1 :=
    (norm_algebraMap_tate_le _).trans u.2
  rw [laurentAwayBallToTrunc_mk hϖ n h _ h1]
  have hsub : tateFinSupp n (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
      (TateSub V E g) u.1) ⊆ {0} := fun k hk ↦ by
    rw [Finset.mem_singleton]; by_contra hk0
    have h0 : (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) u.1).1.coeff
        (Finsupp.single 0 k) = 0 := by
      change (_root_.MvPowerSeries.C u.1).coeff _ = 0
      rw [_root_.MvPowerSeries.coeff_C, ite_eq_right]
      exact fun e ↦ hk0 (by simpa using congrArg (· (0 : Fin 1)) e)
    have hlt := (tateFinSupp_mem_iff n _ k).mpr hk
    rw [h0, norm_zero] at hlt; exact absurd hlt (not_le_of_gt (by positivity))
  rw [tateToTrunc_eq_sum_of_subset hϖ n h h1 hsub, Finset.sum_singleton, pow_zero, mul_one]
  have hu : (⟨(algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) u.1).1.coeff
      (Finsupp.single 0 0), (mvCoeff_norm_le _ _).trans h1⟩ : UnitTorusInt V E g) = u := by
    ext m
    change ((_root_.MvPowerSeries.C u.1).coeff (Finsupp.single (0 : Fin 1) 0)).coeff m = _
    rw [_root_.MvPowerSeries.coeff_C]; simp
  rw [hu]

private lemma laurentAwayBallToTrunc_tateX0 {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g)
    (hm : Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
        tateX0 ∈ LaurentAwayBall h :=
      (Ideal.Quotient.norm_mk_le_norm _ _).trans norm_tateX0_le_one) :
    laurentAwayBallToTrunc hϖ n h ⟨Ideal.Quotient.mk _ tateX0, hm⟩ =
      IsLocalization.Away.invSelf (unitTorusIntToTrunc hϖ n h) := by
  rw [laurentAwayBallToTrunc_mk hϖ n h _ norm_tateX0_le_one]
  have hsub : tateFinSupp n (tateX0 : TateSub V E g) ⊆ {1} := fun k hk ↦ by
    rw [Finset.mem_singleton]; by_contra hk1
    have h0 : (tateX0 : TateSub V E g).1.coeff (Finsupp.single 0 k) = 0 := by
      change (_root_.MvPowerSeries.X (0 : Fin 1)).coeff (Finsupp.single 0 k) = 0
      rw [_root_.MvPowerSeries.coeff_X, ite_eq_right]
      exact fun e ↦ hk1 (by simpa using congrArg (· (0 : Fin 1)) e)
    have hlt := (tateFinSupp_mem_iff n _ k).mpr hk
    rw [h0, norm_zero] at hlt; exact absurd hlt (not_le_of_gt (by positivity))
  rw [tateToTrunc_eq_sum_of_subset hϖ n h norm_tateX0_le_one hsub, Finset.sum_singleton, pow_one]
  have h1 : (⟨(tateX0 : TateSub V E g).1.coeff (Finsupp.single 0 1),
      (mvCoeff_norm_le _ _).trans norm_tateX0_le_one⟩ : UnitTorusInt V E g) = 1 := by
    ext m
    change ((tateX0 : TateSub V E g).1.coeff (Finsupp.single 0 1)).coeff m = _
    dsimp [tateX0]
    rw [_root_.MvPowerSeries.coeff_X, ite_eq_left rfl]
  rw [h1, map_one, map_one, one_mul]

private lemma tateToTrunc_eq_zero_of_norm_le {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) {G : TateSub V E g} (hG : ‖G‖ ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hG1 : ‖G‖ ≤ 1 := hG.trans (pow_le_one₀ (by norm_num) (by norm_num))) :
    tateToTrunc hϖ n h G hG1 = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hz : unitTorusIntToTrunc hϖ n ⟨G.1.coeff (Finsupp.single 0 k),
      (mvCoeff_norm_le G (Finsupp.single 0 k)).trans hG1⟩ = 0 :=
    (unitTorusIntToTrunc_eq_zero_iff hϖ n _).mpr ((mvCoeff_norm_le G (Finsupp.single 0 k)).trans hG)
  rw [hz, map_zero, zero_mul]

/-- Inverse-limit universal property of `LaurentAwayBall h`. -/
theorem existsUnique_toLaurentAwayBall_of_compat {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    (h : UnitTorusInt V E g) {B : Type*} [CommRing B] [Algebra V B]
    (φ : ∀ n : ℕ, B →ₐ[V] Localization.Away (unitTorusIntToTrunc hϖ n h))
    (hcompat : ∀ n b, laurentTruncFactor hϖ n h (φ (n + 1) b) = φ n b) :
    ∃! Φ : B →ₐ[V] LaurentAwayBall h, ∀ n, (laurentAwayBallToTrunc hϖ n h).comp Φ = φ n := by
  classical
  by_cases hlt : ‖h.1‖ < 1
  · have : Subsingleton (LaurentAway h) := laurentAway_subsingleton_of_norm_lt_one hlt
    have : Subsingleton (LaurentAwayBall h) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have hloc (n : ℕ) : Subsingleton (Localization.Away (unitTorusIntToTrunc hϖ n h)) := by
      have hh_half : ‖h.1‖ ≤ 1 / 2 := by
        simpa using norm_lt_zpow_imp_le_succ 0 (by rwa [zpow_zero] : ‖h.1‖ < (1 / 2 : ℝ) ^ (0 : ℤ))
      have hpow : (unitTorusIntToTrunc hϖ n h) ^ (n + 1) = 0 := by
        rw [← map_pow]
        exact (unitTorusIntToTrunc_eq_zero_iff hϖ n _).mpr (norm_pow_le_of_le (by norm_num) hh_half (Nat.succ_pos n))
      have hu : IsUnit (0 : Localization.Away (unitTorusIntToTrunc hϖ n h)) := by
        rw [← map_zero (algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
          (Localization.Away (unitTorusIntToTrunc hϖ n h))), ← hpow, map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (unitTorusIntToTrunc hϖ n h)).pow (n + 1)
      exact subsingleton_of_zero_eq_one ((zero_mul _).symm.trans hu.mul_val_inv)
    refine ⟨{ toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _,
              map_zero' := rfl, map_add' := fun _ _ ↦ Subsingleton.elim _ _,
              commutes' := fun _ ↦ Subsingleton.elim _ _ },
      fun n ↦ AlgHom.ext fun b ↦ @Subsingleton.elim _ (hloc n) _ _,
      fun Φ' _ ↦ AlgHom.ext fun b ↦ Subsingleton.elim _ _⟩
  · have hh : ‖h.1‖ = 1 := le_antisymm h.2 (not_lt.mp hlt)
    let A := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)
    let mk := Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ h.1))
    have hX0_ball : mk tateX0 ∈ LaurentAwayBall h := (Ideal.Quotient.norm_mk_le_norm _ _).trans norm_tateX0_le_one
    have hlim (b : B) : ∃ y : LaurentAwayBall h, ∀ n : ℕ, laurentAwayBallToTrunc hϖ n h y = φ n b := by
      have happrox (n : ℕ) : ∃ z : LaurentAwayBall h, laurentAwayBallToTrunc hϖ n h z = φ n b := by
        obtain ⟨⟨p, ⟨_, d, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (unitTorusIntToTrunc hϖ n h)) (φ n b)
        obtain ⟨U, hU⟩ := unitTorusIntToTrunc_surjective (V := V) (E := E) hϖ (g := g) n p
        have hU_ball : mk (algebraMap A (TateSub V E g) U.1) ∈ LaurentAwayBall h :=
          (Ideal.Quotient.norm_mk_le_norm _ _).trans ((norm_algebraMap_tate_le _).trans U.2)
        refine ⟨⟨mk (algebraMap A (TateSub V E g) U.1), hU_ball⟩ * ⟨mk tateX0, hX0_ball⟩ ^ d, ?_⟩
        rw [map_mul, map_pow, laurentAwayBallToTrunc_algebraMap, laurentAwayBallToTrunc_tateX0, hU]
        dsimp at hp
        have hmul := congrArg (· * (IsLocalization.Away.invSelf (unitTorusIntToTrunc hϖ n h)) ^ d) hp
        rw [mul_assoc, map_pow (algebraMap _ _), ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one] at hmul
        exact hmul.symm
      choose z hz using happrox
      have hstep (n : ℕ) : ‖(z (n + 1)).1 - (z n).1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        norm_le_of_laurentAwayBallToTrunc_eq_zero hϖ n hh (x := z (n + 1) - z n) (by
          rw [map_sub, hz n, ← hcompat n b, ← hz (n + 1), ← AlgHom.comp_apply,
            laurentAwayBallToTrunc_compat, sub_self])
      have hdiff_le (m d : ℕ) : ‖(z (m + d)).1 - (z m).1‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show (z (m + (d + 1))).1 - (z m).1 = ((z (m + d + 1)).1 - (z (m + d)).1) + ((z (m + d)).1 - (z m).1) by ring_nf]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le ((hstep (m + d)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) ih)
      have hcauchy : CauchySeq (fun n ↦ (z n).1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun i hi j hj ↦ ?_⟩
        obtain ⟨di, rfl⟩ := Nat.exists_eq_add_of_le hi; obtain ⟨dj, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [dist_eq_norm, show (z (N + di)).1 - (z (N + dj)).1 = ((z (N + di)).1 - (z N).1) - ((z (N + dj)).1 - (z N).1) by ring,
          sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
        rw [norm_neg]
        exact (max_le (hdiff_le N di) (hdiff_le N dj)).trans_lt
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)).trans_lt hN)
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hL_ball : L ∈ LaurentAwayBall h := le_of_tendsto hL.norm (Eventually.of_forall fun n ↦ (z n).2)
      refine ⟨⟨L, hL_ball⟩, fun n ↦ ?_⟩
      have hLn : ‖L - (z n).1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        refine le_of_tendsto (hL.sub tendsto_const_nhds).norm (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hdiff_le n d
      obtain ⟨G, hGL, hGn⟩ := exists_lift_norm_le (L - (z n).1) n hLn
      have hGn' : ‖G‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]; exact hGn
      have hG1 : ‖G‖ ≤ 1 := hGn'.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hsub : (⟨L, hL_ball⟩ : LaurentAwayBall h) - z n = ⟨mk G, (Ideal.Quotient.norm_mk_le_norm _ _).trans hG1⟩ := Subtype.ext hGL.symm
      rw [← sub_eq_zero, ← hz n, ← map_sub, hsub, laurentAwayBallToTrunc_mk hϖ n h G hG1, tateToTrunc_eq_zero_of_norm_le hϖ n h hGn']
    choose toFun htoFun using hlim
    refine ⟨{ toFun := toFun
              map_one' := sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by rw [map_sub, map_one, htoFun 1 n, map_one, sub_self]
              map_mul' := fun a b ↦ sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by rw [map_sub, map_mul, htoFun (a * b) n, htoFun a n, htoFun b n, map_mul, sub_self]
              map_zero' := sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by rw [map_sub, map_zero, htoFun 0 n, map_zero, sub_self]
              map_add' := fun a b ↦ sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by rw [map_sub, map_add, htoFun (a + b) n, htoFun a n, htoFun b n, map_add, sub_self]
              commutes' := fun v ↦ sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by rw [map_sub, AlgHom.commutes, htoFun _ n, AlgHom.commutes, sub_self] },
      fun n ↦ AlgHom.ext fun b ↦ htoFun b n,
      fun Φ' hΦ' ↦ AlgHom.ext fun b ↦ sub_eq_zero.mp <| eq_zero_of_forall_laurentAwayBallToTrunc_eq_zero hϖ fun n ↦ by
        change laurentAwayBallToTrunc hϖ n h (Φ' b - toFun b) = 0; rw [map_sub, ← AlgHom.comp_apply, hΦ' n, htoFun b n, sub_self]⟩

/-- Every element of `LaurentAway h` becomes integral in `LaurentAwayBall h` after scaling by a
power of the uniformizer `ϖ`. -/
theorem laurentAway_invert_uniformizer {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {h : UnitTorusInt V E g} (x : LaurentAway h) :
    ∃ (k : ℕ) (b : LaurentAwayBall h),
      (algebraMap V (DVRFrac V E) ϖ) ^ (-(k : ℤ)) • (b : LaurentAway h) = x := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ * (1 / 2 : ℝ) ^ k ≤ 1 := by
    by_cases hx : ‖x‖ ≤ 0; · exact ⟨0, by simp; linarith⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (lt_of_not_ge hx)) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, by simpa [← le_div_iff₀' (lt_of_not_ge hx), one_div] using hk.le⟩
  refine ⟨k, ⟨(algebraMap V (DVRFrac V E) ϖ) ^ k • x, (norm_smul_le _ _).trans
    (by rw [norm_pow, norm_uniformizer_eq hϖ]; linarith [mul_comm ‖x‖ ((1 / 2 : ℝ) ^ k)])⟩, ?_⟩
  have hπ_ne : algebraMap V (DVRFrac V E) ϖ ≠ 0 := by rw [← norm_ne_zero_iff, norm_uniformizer_eq hϖ]; norm_num
  rw [smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hπ_ne), one_smul]

end LaurentAwayLimitUniv
end Lib.AlgebraicGeometry.Degeneration
