module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurentBase
import Mathlib.Tactic.Lemma

/-!
# Inverse-Limit Universal Property for `LaurentAwayBall` and `LaurentAway`

Constructs compatible reductions `laurentAwayBallToTrunc hϖ n h : LaurentAwayBall h →ₐ[V]
Localization.Away (unitTorusIntToTrunc hϖ n h)` and proves `existsUnique_toLaurentAwayBall_of_compat`
and `existsUnique_toLaurentAway_of_compat`.
-/

@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.MvPowerSeries
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section LaurentAwayLimit

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]

private lemma norm_algebraMap_tate_le_one {g : ℕ} (v : V) :
    ‖algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)‖ ≤ 1 := by
  refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
  have hcoe : ((algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v) : _root_.MvPowerSeries (Fin 1) _)) =
      _root_.MvPowerSeries.C (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v) := rfl
  rw [hcoe, _root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  split_ifs
  · change ‖Polyannulus.monomial (PolyannulusRadii.unit g) 0 (algebraMap V (DVRFrac V E) v)‖ ≤ 1
    rw [Polyannulus.norm_monomial, unit_polyWeight', mul_one]; exact norm_algebraMap_le_one v
  · simp

def tateFinSupp {g : ℕ} (n : ℕ) (F : TateSub V E g) : Finset ℕ :=
  have ht : Tendsto (fun k : ℕ ↦ ‖F.1.coeff (Finsupp.single 0 k)‖) cofinite (𝓝 0) :=
    (F.2.comp (Finsupp.single_injective (0 : Fin 1)).tendsto_cofinite).congr fun k ↦ by simp [Finsupp.prod]
  (eventually_cofinite.mp <| Metric.tendsto_nhds.mp ht ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)).toFinset

lemma tateFinSupp_mem_iff {g : ℕ} (n : ℕ) (F : TateSub V E g) (k : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ ‖F.1.coeff (Finsupp.single 0 k)‖ ↔ k ∈ tateFinSupp (V := V) (E := E) n F := by
  rw [tateFinSupp, Set.Finite.mem_toFinset]; simp

lemma exists_tateBall_lift {g : ℕ} {h : UnitTorusInt V E g} (x : LaurentAwayBall h) :
    ∃ F : TateSub V E g, Ideal.Quotient.mk _ F = x.1 ∧ ‖F‖ ≤ 1 := by
  obtain ⟨F, h1, h2⟩ := exists_lift_norm_le x.1 (-1) (by rw [neg_add_cancel, zpow_zero]; exact x.2)
  rw [neg_add_cancel, zpow_zero] at h2; exact ⟨F, h1, h2⟩

def tateToTrunc {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    (F : TateSub V E g) (hF : ‖F‖ ≤ 1) : Localization.Away (unitTorusIntToTrunc hϖ n h) :=
  ∑ k ∈ tateFinSupp n F, algebraMap _ _ (unitTorusIntToTrunc hϖ n ⟨F.1.coeff (Finsupp.single 0 k),
    (mvCoeff_norm_le F (Finsupp.single 0 k)).trans hF⟩) * (IsLocalization.Away.invSelf (unitTorusIntToTrunc hϖ n h)) ^ k

lemma tateToTrunc_eq_sum_of_subset {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) {F : TateSub V E g} (hF : ‖F‖ ≤ 1) {S : Finset ℕ} (hsub : tateFinSupp n F ⊆ S) :
    tateToTrunc hϖ n h F hF = ∑ k ∈ S, algebraMap _ _ (unitTorusIntToTrunc hϖ n
      ⟨F.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le F (Finsupp.single 0 k)).trans hF⟩) *
        (IsLocalization.Away.invSelf (unitTorusIntToTrunc hϖ n h)) ^ k := by
  refine Finset.sum_subset hsub fun k _ hk ↦ ?_
  have hlt : ‖F.1.coeff (Finsupp.single 0 k)‖ < (1 / 2 : ℝ) ^ (n + 1) := by
    by_contra! hge; exact hk ((tateFinSupp_mem_iff n F k).mp hge)
  have hz : unitTorusIntToTrunc hϖ n ⟨F.1.coeff (Finsupp.single 0 k),
      (mvCoeff_norm_le F (Finsupp.single 0 k)).trans hF⟩ = 0 :=
    (unitTorusIntToTrunc_eq_zero_iff hϖ n ⟨F.1.coeff (Finsupp.single 0 k),
      (mvCoeff_norm_le F (Finsupp.single 0 k)).trans hF⟩).mpr hlt.le
  rw [hz, map_zero, zero_mul]

private lemma tate_coeff_mul_single {g : ℕ} (A B : _root_.MvPowerSeries (Fin 1)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) (k : ℕ) :
    (A * B).coeff (Finsupp.single 0 k) =
      ∑ i ∈ Finset.range (k + 1), A.coeff (Finsupp.single 0 i) * B.coeff (Finsupp.single 0 (k - i)) := by
  rw [_root_.MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ ↦ p.1 0) (fun p hp ↦ Finset.mem_range.mpr ?_)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i hi ↦ ⟨(Finsupp.single 0 i, Finsupp.single 0 (k - i)),
      Finset.mem_antidiagonal.mpr (by rw [← Finsupp.single_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]),
      by simp⟩) (fun p hp ↦ ?_)
  · have h0 := congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) (Finset.mem_antidiagonal.mp hp); simp at h0; omega
  · have h1 : p₁.1 = p₂.1 := Finsupp.ext fun i ↦ by rw [show i = 0 from Subsingleton.elim i 0]; exact h
    have hp₁' := Finset.mem_antidiagonal.mp hp₁; have hp₂' := Finset.mem_antidiagonal.mp hp₂
    rw [← h1] at hp₂'; exact Prod.ext h1 (add_left_cancel (hp₁'.trans hp₂'.symm))
  · have h0 := congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) (Finset.mem_antidiagonal.mp hp); simp at h0
    exact congrArg₂ (· * ·)
      (congrArg (fun t ↦ _root_.MvPowerSeries.coeff t A) (Finsupp.ext fun i ↦ by rw [show i = 0 from Subsingleton.elim i 0]; simp))
      (congrArg (fun t ↦ _root_.MvPowerSeries.coeff t B) (Finsupp.ext fun i ↦ by rw [show i = 0 from Subsingleton.elim i 0]; simp; omega))

private lemma tateToTrunc_add {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    {F G : TateSub V E g} (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (hFG : ‖F + G‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max F G).trans (max_le hF hG)) :
    tateToTrunc hϖ n h (F + G) hFG = tateToTrunc hϖ n h F hF + tateToTrunc hϖ n h G hG := by
  rw [tateToTrunc_eq_sum_of_subset hϖ n h hFG Finset.subset_union_right,
    tateToTrunc_eq_sum_of_subset hϖ n h hF (Finset.subset_union_left.trans Finset.subset_union_left),
    tateToTrunc_eq_sum_of_subset hϖ n h hG (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (⟨(F + G).1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le _ _).trans hFG⟩ : UnitTorusInt V E g) =
      ⟨F.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le F _).trans hF⟩ +
      ⟨G.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le G _).trans hG⟩ := by ext m; rfl
  rw [hc, map_add, map_add, add_mul]

private lemma tate_coeff_trunc_eq_zero {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    {F : TateSub V E g} (hF : ‖F‖ ≤ 1) {N i : ℕ} (hsub : tateFinSupp n F ⊆ Finset.range N) (hi : N ≤ i) :
    unitTorusIntToTrunc hϖ n ⟨F.1.coeff (Finsupp.single 0 i), (mvCoeff_norm_le F (Finsupp.single 0 i)).trans hF⟩ = 0 := by
  have hlt : ‖F.1.coeff (Finsupp.single 0 i)‖ < (1 / 2 : ℝ) ^ (n + 1) := by
    by_contra! hge; exact absurd (Finset.mem_range.mp (hsub ((tateFinSupp_mem_iff n F i).mp hge))) (not_lt.mpr hi)
  exact (unitTorusIntToTrunc_eq_zero_iff hϖ n ⟨F.1.coeff (Finsupp.single 0 i),
    (mvCoeff_norm_le F (Finsupp.single 0 i)).trans hF⟩).mpr hlt.le

private lemma tateToTrunc_mul {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    {F G : TateSub V E g} (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (hFG : ‖F * G‖ ≤ 1 := (norm_mul_le F G).trans ((mul_le_mul_of_nonneg_left hG (norm_nonneg F)).trans (by simpa using hF))) :
    tateToTrunc hϖ n h (F * G) hFG = tateToTrunc hϖ n h F hF * tateToTrunc hϖ n h G hG := by
  classical
  let N := max ((tateFinSupp n F).sup id + 1) (max ((tateFinSupp n G).sup id + 1) ((tateFinSupp n (F * G)).sup id + 1))
  have hsubF : tateFinSupp n F ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr
    (lt_of_le_of_lt (Finset.le_sup (f := id) hk) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
  have hsubG : tateFinSupp n G ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr (lt_of_le_of_lt
    (Finset.le_sup (f := id) hk) (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (le_max_right _ _))))
  have hsubFG : tateFinSupp n (F * G) ⊆ Finset.range (2 * N) := fun k hk ↦ Finset.mem_range.mpr (lt_of_le_of_lt
    (Finset.le_sup (f := id) hk) (lt_of_lt_of_le (Nat.lt_succ_self _) (((le_max_right _ _).trans (le_max_right _ _)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))))
  let invH : Localization.Away (unitTorusIntToTrunc hϖ n h) := IsLocalization.Away.invSelf (unitTorusIntToTrunc hϖ n h)
  let M := MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))
  let a (i : ℕ) : Localization.Away (unitTorusIntToTrunc hϖ n h) :=
    algebraMap M _ (unitTorusIntToTrunc hϖ n ⟨F.1.coeff (Finsupp.single 0 i), (mvCoeff_norm_le F _).trans hF⟩)
  let b (j : ℕ) : Localization.Away (unitTorusIntToTrunc hϖ n h) :=
    algebraMap M _ (unitTorusIntToTrunc hϖ n ⟨G.1.coeff (Finsupp.single 0 j), (mvCoeff_norm_le G _).trans hG⟩)
  have ha0 i (hi : N ≤ i) : a i = 0 := by dsimp [a]; rw [tate_coeff_trunc_eq_zero hϖ n hF hsubF hi, map_zero]
  have hb0 j (hj : N ≤ j) : b j = 0 := by dsimp [b]; rw [tate_coeff_trunc_eq_zero hϖ n hG hsubG hj, map_zero]
  rw [tateToTrunc_eq_sum_of_subset hϖ n h hFG hsubFG, tateToTrunc_eq_sum_of_subset hϖ n h hF hsubF,
    tateToTrunc_eq_sum_of_subset hϖ n h hG hsubG, Finset.sum_mul_sum]
  have hL : (∑ k ∈ Finset.range (2 * N), algebraMap M (Localization.Away (unitTorusIntToTrunc hϖ n h))
      (unitTorusIntToTrunc hϖ n ⟨(F * G).1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le _ _).trans hFG⟩) * invH ^ k) =
      ∑ p ∈ (Finset.range (2 * N)).sigma (fun k ↦ Finset.range (k + 1)),
        (a p.2 * invH ^ p.2) * (b (p.1 - p.2) * invH ^ (p.1 - p.2)) := by
    symm; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_; symm
    have hc : (⟨(F * G).1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le _ _).trans hFG⟩ : UnitTorusInt V E g) =
        ∑ i ∈ Finset.range (k + 1), ⟨F.1.coeff (Finsupp.single 0 i), (mvCoeff_norm_le F _).trans hF⟩ *
          ⟨G.1.coeff (Finsupp.single 0 (k - i)), (mvCoeff_norm_le G _).trans hG⟩ :=
      Subtype.ext <| (tate_coeff_mul_single F.1 G.1 k).trans
        (map_sum (UnitTorusInt V E g).val
          (fun i ↦ (⟨F.1.coeff (Finsupp.single 0 i), (mvCoeff_norm_le F _).trans hF⟩ : UnitTorusInt V E g) *
            ⟨G.1.coeff (Finsupp.single 0 (k - i)), (mvCoeff_norm_le G _).trans hG⟩)
          (Finset.range (k + 1))).symm
    rw [hc, map_sum, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpow : invH ^ k = invH ^ i * invH ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [map_mul, map_mul, hpow]
    dsimp [a, b, M]; ring
  have hFlt : (∑ p ∈ (Finset.range (2 * N)).sigma (fun k ↦ Finset.range (k + 1)),
      (a p.2 * invH ^ p.2) * (b (p.1 - p.2) * invH ^ (p.1 - p.2))) =
      ∑ p ∈ ((Finset.range (2 * N)).sigma (fun k ↦ Finset.range (k + 1))).filter (fun q ↦ q.2 < N ∧ q.1 - q.2 < N),
        (a p.2 * invH ^ p.2) * (b (p.1 - p.2) * invH ^ (p.1 - p.2)) :=
    (Finset.sum_filter_of_ne fun q _ hne ↦
      ⟨not_le.mp fun hle ↦ hne (by simp [ha0 _ hle]), not_le.mp fun hle ↦ hne (by simp [hb0 _ hle])⟩).symm
  rw [hL, hFlt, ← Finset.sum_product']
  symm; refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    (fun q hq ↦ ?_) (fun p _ ↦ by dsimp [a, b, invH, M]; simp)
  · simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; refine ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [Sigma.mk.inj_iff] at heq; rcases heq with ⟨hsum, hfst⟩; simp at hsum hfst; exact Prod.ext hfst (by omega)
  · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
    exact ⟨(q.2, q.1 - q.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq.2.1, Finset.mem_range.mpr hq.2.2⟩,
      Sigma.ext (by simp; omega) (by simp)⟩

private lemma tateToTrunc_algebraMap {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) (v : V) :
    tateToTrunc hϖ n h (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)) (norm_algebraMap_tate_le_one v) =
      algebraMap V (Localization.Away (unitTorusIntToTrunc hϖ n h)) v := by
  have hsub : tateFinSupp n (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)) ⊆ {0} := fun k hk ↦ by
    rw [Finset.mem_singleton]; by_contra hk0
    have h0 : (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
        (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)).1.coeff (Finsupp.single 0 k) = 0 := by
      change (_root_.MvPowerSeries.C (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)).coeff _ = 0
      rw [_root_.MvPowerSeries.coeff_C, ite_eq_right]; exact fun h ↦ hk0 (by simpa using congrArg (· (0 : Fin 1)) h)
    have hlt := (tateFinSupp_mem_iff n _ k).mpr hk
    rw [h0, norm_zero] at hlt; exact absurd hlt (not_le_of_gt (by positivity))
  rw [tateToTrunc_eq_sum_of_subset hϖ n h _ hsub, Finset.sum_singleton, pow_zero, mul_one]
  have h0 : (algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)).1.coeff (Finsupp.single 0 0) =
      algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v := by
    change (_root_.MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 0) (_root_.MvPowerSeries.C
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v))) = _
    rw [_root_.MvPowerSeries.coeff_C]; simp
  have heq : (⟨(algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
      (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v)).1.coeff (Finsupp.single 0 0),
      (mvCoeff_norm_le _ _).trans (norm_algebraMap_tate_le_one v)⟩ : UnitTorusInt V E g) = algebraMap V _ v := by
    ext m; exact congrArg (fun p : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) ↦ p.coeff m) h0
  rw [heq, AlgHom.commutes]; rfl

private def laurentGen {g : ℕ} (h : UnitTorusInt V E g) : TateSub V E g :=
  algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) h.1 *
    ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X (fun _ : Fin 1 ↦ 1) 0⟩ - 1

private lemma norm_laurentGen_le_one {g : ℕ} (h : UnitTorusInt V E g) : ‖laurentGen h‖ ≤ 1 := by
  dsimp [laurentGen]; rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ (-1 : TateSub V E g)).trans (max_le ((norm_mul_le _ _).trans ?_) (by simp))
  refine (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  · refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
    have hcoe : ((algebraMap (Polyannulus _ g _) (TateSub V E g) h.1 : _root_.MvPowerSeries (Fin 1) _)) = _root_.MvPowerSeries.C h.1 := rfl
    rw [hcoe, _root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    split_ifs; exact h.2; simp
  · refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
    simp only [_root_.MvPowerSeries.coeff_X, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]; split_ifs <;> simp

private lemma tateToTrunc_gen_eq_zero {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) : tateToTrunc hϖ n h (laurentGen h) (norm_laurentGen_le_one h) = 0 := by
  have hcoeff (k : ℕ) : (laurentGen h).1.coeff (Finsupp.single 0 k) = if k = 1 then h.1 else if k = 0 then -1 else 0 := by
    change (_root_.MvPowerSeries.C h.1 * _root_.MvPowerSeries.X (0 : Fin 1) - 1).coeff (Finsupp.single (0 : Fin 1) k) = _
    rw [map_sub, _root_.MvPowerSeries.coeff_C_mul, _root_.MvPowerSeries.coeff_X, _root_.MvPowerSeries.coeff_one]
    have h1 : (Finsupp.single (0 : Fin 1) k = Finsupp.single 0 1) ↔ k = 1 :=
      ⟨fun e ↦ by simpa using congrArg (· (0 : Fin 1)) e, fun e ↦ by subst e; rfl⟩
    have h0 : (Finsupp.single (0 : Fin 1) k = 0) ↔ k = 0 :=
      ⟨fun e ↦ by simpa using congrArg (· (0 : Fin 1)) e, fun e ↦ by subst e; simp⟩
    split_ifs with c1 c0 <;> simp_all
  have hsub : tateFinSupp n (laurentGen h) ⊆ {0, 1} := fun k hk ↦ by
    by_contra hk01; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk01
    have hc := (tateFinSupp_mem_iff n (laurentGen h) k).mpr hk
    rw [hcoeff k, ite_eq_right hk01.2, ite_eq_right hk01.1, norm_zero] at hc; exact absurd hc (not_le_of_gt (by positivity))
  rw [tateToTrunc_eq_sum_of_subset hϖ n h (norm_laurentGen_le_one h) hsub, Finset.sum_pair (by decide)]
  have hc0 : (⟨(laurentGen h).1.coeff (Finsupp.single 0 0),
      (mvCoeff_norm_le _ _).trans (norm_laurentGen_le_one h)⟩ : UnitTorusInt V E g) = -1 := by
    ext m; dsimp; rw [hcoeff 0]; simp
  have hc1 : (⟨(laurentGen h).1.coeff (Finsupp.single 0 1),
      (mvCoeff_norm_le _ _).trans (norm_laurentGen_le_one h)⟩ : UnitTorusInt V E g) = h := by
    ext m; dsimp; rw [hcoeff 1]; simp
  rw [hc0, hc1, map_neg, map_one, map_neg, map_one, pow_zero, mul_one, pow_one,
    IsLocalization.Away.mul_invSelf, neg_add_cancel]

private lemma tateToTrunc_congr {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    {F₁ F₂ : TateSub V E g} (h1 : ‖F₁‖ ≤ 1) (h2 : ‖F₂‖ ≤ 1) (heq : F₁ = F₂) :
    tateToTrunc hϖ n h F₁ h1 = tateToTrunc hϖ n h F₂ h2 := by subst heq; rfl

private lemma tateToTrunc_neg {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    {F : TateSub V E g} (hF : ‖F‖ ≤ 1) (hneg : ‖-F‖ ≤ 1 := by simpa using hF) :
    tateToTrunc hϖ n h (-F) hneg = -tateToTrunc hϖ n h F hF := by
  have hsub : tateFinSupp n (-F) ⊆ tateFinSupp n F := fun k hk ↦ (tateFinSupp_mem_iff n F k).mp
    (by simpa using (tateFinSupp_mem_iff n (-F) k).mpr hk)
  rw [tateToTrunc_eq_sum_of_subset hϖ n h hneg hsub, tateToTrunc, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (⟨(-F).1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le _ _).trans hneg⟩ : UnitTorusInt V E g) =
      -⟨F.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le F _).trans hF⟩ := by ext m; rfl
  rw [hc, map_neg, map_neg, neg_mul]

private lemma tateToTrunc_sub {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    {F G : TateSub V E g} (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hFG : ‖F - G‖ ≤ 1) :
    tateToTrunc hϖ n h (F - G) hFG = tateToTrunc hϖ n h F hF - tateToTrunc hϖ n h G hG := by
  have hsum : ‖F + -G‖ ≤ 1 := by simpa [← sub_eq_add_neg] using hFG
  rw [tateToTrunc_congr hϖ n h hFG hsum (sub_eq_add_neg F G),
    tateToTrunc_add hϖ n h hF (by simpa using hG) hsum, tateToTrunc_neg hϖ n h hG (by simpa using hG), sub_eq_add_neg]

private lemma tateToTrunc_eq_of_mk_eq {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) {F₁ F₂ : TateSub V E g} (h1 : ‖F₁‖ ≤ 1) (h2 : ‖F₂‖ ≤ 1)
    (heq : Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1) F₁ =
      Ideal.Quotient.mk _ F₂) :
    tateToTrunc hϖ n h F₁ h1 = tateToTrunc hϖ n h F₂ h2 := by
  have hmem : F₁ - F₂ ∈ Ideal.span {laurentGen h} := by
    rw [laurentGen, ← laurentFractionIdeal_unitTorus_eq_span h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hmem
  have hdiff : ‖F₁ - F₂‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max F₁ (-F₂)).trans (max_le h1 (by simpa using h2))
  have hG1 : ‖G‖ ≤ 1 := _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
    simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    refine norm_mul_hY_sub_one h.2 G.1 (M := 1) (fun t' ↦ ?_) t
    simpa [laurentGen, hG] using (mvCoeff_norm_le (F₁ - F₂) t').trans hdiff
  rw [← sub_eq_zero, ← tateToTrunc_sub hϖ n h h1 h2 hdiff,
    tateToTrunc_congr hϖ n h hdiff ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hG1
      (norm_nonneg _)).trans (by simpa using norm_laurentGen_le_one h))) hG,
    tateToTrunc_mul hϖ n h (norm_laurentGen_le_one h) hG1, tateToTrunc_gen_eq_zero, zero_mul]

/-- Compatible reduction `V`-algebra homs on `LaurentAwayBall h` to `Localization.Away (unitTorusIntToTrunc hϖ n h)`. -/
def laurentAwayBallToTrunc {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g) :
    LaurentAwayBall h →ₐ[V] Localization.Away (unitTorusIntToTrunc hϖ n h) :=
  let liftT (x : LaurentAwayBall h) := exists_tateBall_lift x
  { toFun := fun x ↦ tateToTrunc hϖ n h (Classical.choose (liftT x)) (Classical.choose_spec (liftT x)).2
    map_one' := by
      rw [tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (liftT 1)).2 (norm_algebraMap_tate_le_one 1)
        (by rw [(Classical.choose_spec (liftT 1)).1]; simp), tateToTrunc_algebraMap, map_one]
    map_mul' := fun x y ↦ by
      have hx := Classical.choose_spec (liftT x); have hy := Classical.choose_spec (liftT y)
      rw [tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (liftT (x * y))).2
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)).trans (by simpa using hx.2)))
        (by rw [(Classical.choose_spec (liftT (x * y))).1, map_mul, hx.1, hy.1]; rfl), tateToTrunc_mul]
    map_zero' := by
      rw [tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (liftT 0)).2 (norm_algebraMap_tate_le_one 0)
        (by rw [(Classical.choose_spec (liftT 0)).1]; simp), tateToTrunc_algebraMap, map_zero]
    map_add' := fun x y ↦ by
      have hx := Classical.choose_spec (liftT x); have hy := Classical.choose_spec (liftT y)
      rw [tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (liftT (x + y))).2
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2))
        (by rw [(Classical.choose_spec (liftT (x + y))).1, map_add, hx.1, hy.1]; rfl), tateToTrunc_add]
    commutes' := fun v ↦ by
      rw [tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (liftT (algebraMap V _ v))).2
        (norm_algebraMap_tate_le_one v) (by rw [(Classical.choose_spec (liftT (algebraMap V _ v))).1]; rfl),
        tateToTrunc_algebraMap] }

lemma laurentAwayBallToTrunc_mk {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g)
    (F : TateSub V E g) (hF : ‖F‖ ≤ 1)
    (hm : Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1) F ∈ LaurentAwayBall h :=
      (Ideal.Quotient.norm_mk_le_norm _ _).trans hF) :
    laurentAwayBallToTrunc hϖ n h ⟨Ideal.Quotient.mk _ F, hm⟩ = tateToTrunc hϖ n h F hF :=
  tateToTrunc_eq_of_mk_eq hϖ n h (Classical.choose_spec (exists_tateBall_lift ⟨Ideal.Quotient.mk _ F, hm⟩)).2 hF
    (Classical.choose_spec (exists_tateBall_lift ⟨Ideal.Quotient.mk _ F, hm⟩)).1

/-- Compatibility transition map `Localization.Away (toTrunc (n+1) h) →ₐ[V] Localization.Away (toTrunc n h)`. -/
def laurentTruncFactor {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g) :
    Localization.Away (unitTorusIntToTrunc hϖ (n + 1) h) →ₐ[V]
      Localization.Away (unitTorusIntToTrunc hϖ n h) :=
  let φ : MonoidAlgebra (TruncRing ϖ (n + 1)) (Multiplicative (Fin g →₀ ℤ)) →+*
      Localization.Away (unitTorusIntToTrunc hϖ n h) :=
    (algebraMap _ _).comp (MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n))
  have hunit : IsUnit (φ (unitTorusIntToTrunc hϖ (n + 1) h)) := by
    change IsUnit (algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ n h))
      (MonoidAlgebra.mapRingHom _ (truncFactor ϖ n) (unitTorusIntToTrunc hϖ (n + 1) h)))
    rw [truncFactor_comp_unitTorusIntToTrunc]; exact IsLocalization.Away.algebraMap_isUnit _
  { toRingHom := IsLocalization.Away.lift (unitTorusIntToTrunc hϖ (n + 1) h) hunit
    commutes' := fun v ↦ by
      change IsLocalization.Away.lift _ hunit (algebraMap V _ v) = algebraMap V _ v
      rw [IsScalarTower.algebraMap_apply V (MonoidAlgebra (TruncRing ϖ (n + 1)) (Multiplicative (Fin g →₀ ℤ))) _,
        IsLocalization.Away.lift_eq]
      dsimp [φ]; rw [MonoidAlgebra.mapRingHom_single]
      have hmk : (truncFactor ϖ n) (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1 + 1)} : Set V)) v) =
          Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) v := DFunLike.congr_fun (truncFactor_comp_mk ϖ n) v
      rw [hmk]; rfl }

lemma laurentAwayBallToTrunc_compat {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (h : UnitTorusInt V E g) :
    (laurentTruncFactor hϖ n h).comp (laurentAwayBallToTrunc hϖ (n + 1) h) = laurentAwayBallToTrunc hϖ n h := by
  ext x; obtain ⟨F, hxF, hF⟩ := exists_tateBall_lift x
  have hx' : x = ⟨Ideal.Quotient.mk _ F, (Ideal.Quotient.norm_mk_le_norm _ _).trans hF⟩ := Subtype.ext hxF.symm
  rw [hx', AlgHom.comp_apply, laurentAwayBallToTrunc_mk hϖ (n + 1) h F hF,
    laurentAwayBallToTrunc_mk hϖ n h F hF]
  have hsub : tateFinSupp n F ⊆ tateFinSupp (n + 1) F := fun k hk ↦ (tateFinSupp_mem_iff (n + 1) F k).mp
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_succ (n + 1))).trans
      ((tateFinSupp_mem_iff n F k).mpr hk))
  rw [tateToTrunc_eq_sum_of_subset hϖ (n + 1) h hF (Finset.Subset.refl _),
    tateToTrunc_eq_sum_of_subset hϖ n h hF hsub, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow]; congr 1
  · dsimp [laurentTruncFactor]; rw [IsLocalization.Away.lift_eq]
    exact congrArg
      (algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
        (Localization.Away (unitTorusIntToTrunc hϖ n h)))
      (truncFactor_comp_unitTorusIntToTrunc hϖ n _)
  · refine congrArg (· ^ k)
      (IsUnit.mul_left_cancel (IsLocalization.Away.algebraMap_isUnit (unitTorusIntToTrunc hϖ n h)) ?_)
    have hmul := congrArg (laurentTruncFactor hϖ n h) (IsLocalization.Away.mul_invSelf (unitTorusIntToTrunc hϖ (n + 1) h))
    rw [map_mul, map_one] at hmul
    have h1 : laurentTruncFactor hϖ n h
        (algebraMap (MonoidAlgebra (TruncRing ϖ (n + 1)) (Multiplicative (Fin g →₀ ℤ))) _
          (unitTorusIntToTrunc hϖ (n + 1) h)) =
        algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))) _
          (unitTorusIntToTrunc hϖ n h) := by
      dsimp [laurentTruncFactor]; rw [IsLocalization.Away.lift_eq]
      exact congrArg
        (algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
          (Localization.Away (unitTorusIntToTrunc hϖ n h)))
        (truncFactor_comp_unitTorusIntToTrunc hϖ n h)
    rw [h1] at hmul; exact hmul.trans (IsLocalization.Away.mul_invSelf (unitTorusIntToTrunc hϖ n h)).symm

end LaurentAwayLimit

end Lib.AlgebraicGeometry.Degeneration
