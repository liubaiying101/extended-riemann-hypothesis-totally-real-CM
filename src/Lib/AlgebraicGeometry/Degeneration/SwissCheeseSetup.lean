module

public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! 1D Swiss-cheese center/radius extraction (`exists_swissCheese_centers_and_radius`) and disc unit-ball perturbation (`polyannulus_unit_ball_perturbation`). -/
@[expose] public section
noncomputable section
open Filter Polynomial TauCeti
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

section Helpers
@[simp] private lemma polyannulusWeight_unit {g : ℕ} (m : Fin g → ℤ) :
    polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 := polyannulusWeight_one m

/-- Coefficient-wise pushforward of convergent Laurent series along a `NormedAlgebra` extension. -/
def polyannulusMap {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] {g : ℕ} (r : PolyannulusRadii g) :
    Polyannulus K g r →+* Polyannulus L g r where
  toFun f := ⟨fun m ↦ algebraMap K L (f.coeff m), by simpa [norm_algebraMap'] using f.tendsto_zero⟩
  map_one' := Polyannulus.ext fun m ↦ by by_cases hm : m = 0 <;> simp [← Polyannulus.monomial_zero_one, hm]
  map_mul' f h := Polyannulus.ext fun m ↦ by
    simp only [Polyannulus.mul_coeff]
    exact (((Polyannulus.summable_mul_coeff f h m).hasSum.map (algebraMap K L).toAddMonoidHom (continuous_algebraMap K L)).tsum_eq.symm).trans (tsum_congr fun _ ↦ map_mul (algebraMap K L) _ _)
  map_zero' := Polyannulus.ext fun _ ↦ by simp
  map_add' _ _ := Polyannulus.ext fun _ ↦ map_add _ _ _

@[simp] theorem polyannulusMap_coeff {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra K L] {g : ℕ} (r : PolyannulusRadii g) (f : Polyannulus K g r) (m : Fin g → ℤ) :
    (polyannulusMap r f).coeff m = algebraMap K L (f.coeff m) := rfl

@[simp] theorem polyannulusMap_monomial {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra K L] {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) :
    polyannulusMap r (Polyannulus.monomial r m a) = Polyannulus.monomial r m (algebraMap K L a) :=
  Polyannulus.ext fun n ↦ by by_cases hn : n = m <;> simp [hn]

theorem norm_polyannulusMap {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [NormedAlgebra K L] {g : ℕ} (r : PolyannulusRadii g) (f : Polyannulus K g r) :
    ‖polyannulusMap (L := L) r f‖ = ‖f‖ := by simp only [Polyannulus.norm_def, polyannulusMap_coeff, norm_algebraMap']

private lemma polyannulus_finset_sum_coeff {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g} {ι : Type*}
    (s : Finset ι) (f : ι → Polyannulus K g r) (m : Fin g → ℤ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polyannulus.add_coeff, ih]

private lemma polyannulus_monomial_pow {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) (k : ℕ) :
    Polyannulus.monomial r m a ^ k = Polyannulus.monomial r (k • m) (a ^ k) := by
  induction k with | zero => simp [Polyannulus.monomial_zero_one] | succ k ih => rw [pow_succ, ih, Polyannulus.monomial_mul, succ_nsmul, pow_succ]

private lemma pointNorm_sub_le' {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) (a b : A) :
    pointNorm K x (a - b) ≤ max (pointNorm K x a) (pointNorm K x b) := by
  have hneg : pointNorm K x (-b) = pointNorm K x b := by
    rw [show -b = algebraMap K A (-1) * b by simp, hA.pointNorm_mul, pointNorm_algebraMap, norm_neg, norm_one, one_mul]
  rw [sub_eq_add_neg]; exact (hA.pointNorm_add_le x a (-b)).trans_eq (by rw [hneg])

private lemma pointNorm_sub_eq_of_lt {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) {a b : A} (hlt : pointNorm K x (a - b) < pointNorm K x a) :
    pointNorm K x b = pointNorm K x a :=
  le_antisymm (by rw [show b = a - (a - b) by ring]; exact (pointNorm_sub_le' hA x _ _).trans (max_le le_rfl hlt.le))
    (by have h := hA.pointNorm_add_le x b (a - b); rw [add_sub_cancel] at h; exact (le_max_iff.mp h).resolve_right fun h' ↦ absurd (h'.trans_lt hlt) (lt_irrefl _))

private lemma pointNorm_monomial_unit_one {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (x : MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g))) (m : Fin g → ℤ) :
    pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit g) m 1) = 1 := by
  have hA := isAffinoidAlgebra_polyannulus (K := K) (isValueGroupRadii_unit K g)
  have h1 : pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit g) m 1) ≤ 1 := (hA.pointNorm_le_norm x _).trans (by simp [Polyannulus.norm_monomial])
  have h2 : pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit g) (-m) 1) ≤ 1 := (hA.pointNorm_le_norm x _).trans (by simp [Polyannulus.norm_monomial])
  have hp : pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit g) m 1) * pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit g) (-m) 1) = 1 := by
    rw [← hA.pointNorm_mul, Polyannulus.monomial_mul, add_neg_cancel, mul_one, Polyannulus.monomial_zero_one, pointNorm_one]
  nlinarith [pointNorm_nonneg (K := K) (x := x) (Polyannulus.monomial (PolyannulusRadii.unit g) m 1),
    pointNorm_nonneg (K := K) (x := x) (Polyannulus.monomial (PolyannulusRadii.unit g) (-m) 1)]

end Helpers

section RootAndPolyApprox

/-- Any root of a monic ultrametric polynomial with unit constant term and coefficients of norm `≤ 1` has norm `1`. -/
theorem norm_root_eq_one_of_monic_norm_le_one {L : Type*} [NormedField L] [IsUltrametricDist L]
    {P : Polynomial L} (hP : P.Monic) (h0 : ‖P.coeff 0‖ = 1) (hle : ∀ k, ‖P.coeff k‖ ≤ 1) {a : L} (ha : P.eval a = 0) : ‖a‖ = 1 := by
  have hd0 : 0 < P.natDegree := by
    by_contra h; have hd := Nat.le_zero.mp (not_lt.mp h)
    have hP1 : P = 1 := by rw [eq_C_of_natDegree_eq_zero hd, show P.coeff 0 = 1 by simpa [Polynomial.leadingCoeff, hd] using hP.leadingCoeff, map_one]
    rw [hP1, eval_one] at ha; exact one_ne_zero ha
  rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
  · have hsum : P.coeff 0 = -∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * a ^ (k + 1) := by
      rw [eval_eq_sum_range, Finset.sum_range_succ'] at ha; simp only [pow_zero, mul_one] at ha; exact eq_neg_of_add_eq_zero_right ha
    have hlt1 : ‖P.coeff 0‖ ≤ ‖a‖ := by
      rw [hsum, norm_neg]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg a) fun k _ ↦ ?_
      calc ‖P.coeff (k + 1) * a ^ (k + 1)‖ = ‖P.coeff (k + 1)‖ * ‖a‖ ^ (k + 1) := by rw [norm_mul, norm_pow]
        _ ≤ 1 * ‖a‖ ^ 1 := mul_le_mul (hle _) (pow_le_pow_of_le_one (norm_nonneg a) hlt.le (Nat.succ_pos k)) (pow_nonneg (norm_nonneg a) _) zero_le_one
        _ = ‖a‖ := by simp
    exact absurd ((h0.symm.trans_le hlt1).trans_lt hlt) (lt_irrefl _)
  · exact heq
  · have hsum : a ^ P.natDegree = -∑ k ∈ Finset.range P.natDegree, P.coeff k * a ^ k := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at ha; exact eq_neg_of_add_eq_zero_right ha
    have hle1 : ‖a‖ ^ P.natDegree ≤ ‖a‖ ^ (P.natDegree - 1) := by
      rw [← norm_pow, hsum, norm_neg]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg a) _) fun k hk ↦ ?_
      rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg a) _) (hle k)).trans (pow_le_pow_right₀ hgt.le (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
    exact absurd (hle1.trans_lt (pow_lt_pow_right₀ hgt (Nat.pred_lt hd0.ne'))) (lt_irrefl _)

/-- Any nonzero element `g₀` of `Polyannulus K 1 (unit 1)` can be shifted and scaled to agree up
to norm `η < 1` with a monic polynomial in `X₁` having coefficients of norm `≤ 1` and unit constant term. -/
theorem exists_poly_approx_of_polyannulus_ne_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (g₀ : Polyannulus K 1 (PolyannulusRadii.unit 1)) (hg₀ : g₀ ≠ 0) :
    ∃ (u_c : Kˣ) (m : ℤ) (d : ℕ) (P : Polynomial K) (η : ℝ), P.Monic ∧ P.natDegree = d ∧ ‖P.coeff 0‖ = 1 ∧ (∀ k, ‖P.coeff k‖ ≤ 1) ∧ 0 ≤ η ∧ η < 1 ∧
      ‖Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀ -
        Polynomial.aeval (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ (1 : ℤ)) (1 : K)) P‖ ≤ η := by
  classical
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀
  have hfin_n : {n : ℤ | ‖g₀‖ ≤ ‖g₀.coeff (fun _ ↦ n)‖}.Finite := by
    have hfv := g₀.finite_norm_coeff_mul_weight_ge hg₀_pos; simp only [polyannulusWeight_unit, mul_one] at hfv
    exact hfv.preimage (Function.Injective.injOn fun _ _ h ↦ congrFun h 0)
  let S : Finset ℤ := hfin_n.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := g₀.exists_norm_coeff_mul_weight_eq_norm; simp only [polyannulusWeight_unit, mul_one] at hv
    rw [show v = fun _ : Fin 1 ↦ v 0 from funext fun i ↦ by fin_cases i; rfl] at hv; exact ⟨v 0, hfin_n.mem_toFinset.mpr hv.ge⟩
  let m := S.min' hS_ne; let M := S.max' hS_ne; let d := (M - m).toNat
  have hd_eq : (d : ℤ) = M - m := Int.toNat_of_nonneg (sub_nonneg.mpr (S.min'_le M (S.max'_mem hS_ne)))
  have h_norm {n : ℤ} (hn : n ∈ S) : ‖g₀.coeff (fun _ ↦ n)‖ = ‖g₀‖ :=
    le_antisymm (by simpa using Polyannulus.norm_coeff_mul_weight_le g₀ (fun _ ↦ n)) (hfin_n.mem_toFinset.mp hn)
  have hM_norm : ‖g₀.coeff (fun _ ↦ M)‖ = ‖g₀‖ := h_norm (S.max'_mem hS_ne); have hm_norm : ‖g₀.coeff (fun _ ↦ m)‖ = ‖g₀‖ := h_norm (S.min'_mem hS_ne)
  have hcM_ne : g₀.coeff (fun _ ↦ M) ≠ 0 := norm_ne_zero_iff.mp (hM_norm ▸ hg₀_pos.ne')
  let u_c : Kˣ := Units.mk0 (g₀.coeff (fun _ ↦ M))⁻¹ (inv_ne_zero hcM_ne)
  let g₁ := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀
  have hg₁_coeff (n : ℤ) : g₁.coeff (fun _ ↦ n) = (u_c : K) * g₀.coeff (fun _ ↦ m + n) := by
    rw [Polyannulus.mul_coeff, tsum_eq_single (fun _ ↦ -m) (fun a ha ↦ by simp [Polyannulus.monomial_coeff, ha])]
    simp only [Polyannulus.monomial_coeff, ↓reduceIte]; congr 2; ext i; exact (sub_neg_eq_add n m).trans (add_comm n m)
  have hg₁_norm (n : ℤ) : ‖g₁.coeff (fun _ ↦ n)‖ ≤ 1 := by
    rw [hg₁_coeff, norm_mul, show ‖(u_c : K)‖ = ‖g₀‖⁻¹ by simp [u_c, hM_norm]]
    exact (mul_le_mul_of_nonneg_left (by simpa using Polyannulus.norm_coeff_mul_weight_le g₀ (fun _ ↦ m + n)) (inv_nonneg.mpr hg₀_pos.le)).trans_eq (inv_mul_cancel₀ hg₀_pos.ne')
  have hg₁_lt (n : ℤ) (hn : ¬ (0 ≤ n ∧ n ≤ d)) : ‖g₁.coeff (fun _ ↦ n)‖ < 1 := by
    have hnot : m + n ∉ S := fun h ↦ hn ⟨by linarith [S.min'_le _ h], by linarith [S.le_max' _ h, hd_eq]⟩
    rw [hg₁_coeff, norm_mul, show ‖(u_c : K)‖ = ‖g₀‖⁻¹ by simp [u_c, hM_norm]]
    exact (mul_lt_mul_of_pos_left (not_le.mp fun h ↦ hnot (hfin_n.mem_toFinset.mpr h)) (inv_pos.mpr hg₀_pos)).trans_eq (inv_mul_cancel₀ hg₀_pos.ne')
  let P : Polynomial K := ∑ k ∈ Finset.range (d + 1), Polynomial.C (g₁.coeff (fun _ ↦ (k : ℤ))) * Polynomial.X ^ k
  have hP_coeff (k : ℕ) : P.coeff k = if k ≤ d then g₁.coeff (fun _ ↦ (k : ℤ)) else 0 := by
    rw [← Polynomial.lcoeff_apply]; simp only [P, map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; split_ifs with hk
    · exact (Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) fun hk' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk').trans (by simp)
    · exact Finset.sum_eq_zero fun b hb ↦ by have := Finset.mem_range.mp hb; simp [show k ≠ b by omega]
  have hP_deg : P.natDegree = d := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by simp [hP_coeff, not_le.mpr hk])
    (le_natDegree_of_ne_zero (by rw [hP_coeff]; simp [hg₁_coeff, show m + (d : ℤ) = M by omega, u_c, inv_mul_cancel₀ hcM_ne]))
  have hP_monic : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff]; simp [hg₁_coeff, show m + (d : ℤ) = M by omega, u_c, inv_mul_cancel₀ hcM_ne]
  have hP_0 : ‖P.coeff 0‖ = 1 := by rw [hP_coeff]; simp [hg₁_coeff, u_c, hM_norm, hm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  let X₁ : Polyannulus K 1 (PolyannulusRadii.unit 1) := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1
  have hP_aeval_coeff (n : ℤ) : (Polynomial.aeval X₁ P).coeff (fun _ ↦ n) = if 0 ≤ n ∧ n ≤ d then g₁.coeff (fun _ ↦ n) else 0 := by
    simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X, polyannulus_finset_sum_coeff]
    have hterm (k : ℕ) : (algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1)) (g₁.coeff (fun _ ↦ (k : ℤ))) * X₁ ^ k).coeff (fun _ ↦ n) = if n = k then g₁.coeff (fun _ ↦ (k : ℤ)) else 0 := by
      rw [Polyannulus.algebraMap_eq_monomial, polyannulus_monomial_pow, Polyannulus.monomial_mul, zero_add, one_pow, mul_one, Polyannulus.monomial_coeff]
      congr 1; exact propext ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by ext i; simp [h]⟩
    simp_rw [hterm]; split_ifs with hn
    · exact (Finset.sum_eq_single n.toNat (fun k _ hk ↦ by simp [show n ≠ k by omega]) fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm).trans (by simp [Int.toNat_of_nonneg hn.1])
    · exact Finset.sum_eq_zero fun k hk ↦ by have := Finset.mem_range.mp hk; simp [show n ≠ k by omega]
  have hη_lt : ‖g₁ - Polynomial.aeval X₁ P‖ < 1 := by
    obtain ⟨v, hv⟩ := (g₁ - Polynomial.aeval X₁ P).exists_norm_coeff_mul_weight_eq_norm; simp only [polyannulusWeight_unit, mul_one] at hv
    rw [← hv, show v = fun _ ↦ v 0 from funext fun i ↦ by fin_cases i; rfl, Polyannulus.sub_coeff, hP_aeval_coeff]
    split_ifs with h0d; · simp
    · simpa using hg₁_lt (v 0) h0d
  exact ⟨u_c, m, d, P, _, hP_monic, hP_deg, hP_0, fun k ↦ by rw [hP_coeff]; split_ifs; exacts [hg₁_norm _, by simp], norm_nonneg _, hη_lt, le_rfl⟩

end RootAndPolyApprox

section SwissCheeseCover

private lemma exists_list_ultrametric_reps {E : Type*} [NormedField E] (S : Finset E) :
    ∃ L : List E, (∀ x ∈ L, x ∈ S) ∧ L.Pairwise (fun x y ↦ 1 ≤ ‖x - y‖) ∧ ∀ a ∈ S, ∃ b ∈ L, ‖a - b‖ < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, .nil, by simp⟩
  | insert a S _ ih =>
    obtain ⟨L, hLS, hLp, hLcov⟩ := ih; by_cases hcov : ∃ b ∈ L, ‖a - b‖ < 1
    · exact ⟨L, fun x hx ↦ Finset.mem_insert_of_mem (hLS x hx), hLp, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hcov) (hLcov x)⟩
    · push Not at hcov
      refine ⟨a :: L, fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) (fun hx ↦ Finset.mem_insert_of_mem (hLS x hx)),
        List.pairwise_cons.mpr ⟨hcov, hLp⟩, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨a, List.mem_cons_self, by simp [h]⟩) fun hxS ↦ ?_⟩
      obtain ⟨b, hbL, hlt⟩ := hLcov x hxS; exact ⟨b, List.mem_cons_of_mem a hbL, hlt⟩

private lemma pointNorm_shift_scale_ge {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] (u_c : Kˣ) (m : ℤ)
    (g₀ : Polyannulus K 1 (PolyannulusRadii.unit 1)) (x : MaximalSpectrum (Polyannulus L 1 (PolyannulusRadii.unit 1))) {c : ℝ}
    (hc : c ≤ pointNorm L x (polyannulusMap (PolyannulusRadii.unit 1) (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀))) :
    c / ‖(u_c : K)‖ ≤ pointNorm L x (polyannulusMap (PolyannulusRadii.unit 1) g₀) := by
  have hA := isAffinoidAlgebra_polyannulus (K := L) (isValueGroupRadii_unit L 1)
  have heq : polyannulusMap (PolyannulusRadii.unit 1) (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀) =
      algebraMap L _ (algebraMap K L (u_c : K)) * Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (1 : L) * polyannulusMap (PolyannulusRadii.unit 1) g₀ := by
    simp [map_mul, Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul]
  rw [heq, hA.pointNorm_mul, hA.pointNorm_mul, pointNorm_algebraMap, norm_algebraMap', pointNorm_monomial_unit_one, mul_one] at hc
  rwa [div_le_iff₀ (norm_pos_iff.mpr u_c.ne_zero), mul_comm]

private lemma swissCheese_poly_lower_bound {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] {u_c : Kˣ} {m : ℤ} (d : ℕ) {P : Polynomial K} {η : ℝ}
    {g₀ : Polyannulus K 1 (PolyannulusRadii.unit 1)} (hg₁_approx : ‖Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀ -
      Polynomial.aeval (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ (1 : ℤ)) (1 : K)) P‖ ≤ η)
    {M : ℕ} (b : Fin M → L) (π_ε : Lˣ) (sL : Multiset L) (hs_card : Multiset.card sL = d) (hP_L : P.map (algebraMap K L) = (sL.map fun a ↦ Polynomial.X - Polynomial.C a).prod)
    (hcov : ∀ a ∈ sL, ∃ j : Fin M, ‖a - b j‖ < ‖(π_ε : L)‖) (hη_lt : η < ‖(π_ε : L)‖ ^ d) (x : MaximalSpectrum (Polyannulus L 1 (PolyannulusRadii.unit 1)))
    (hx : ∀ j : Fin M, ‖(π_ε : L)‖ ≤ pointNorm L x (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1 - algebraMap L _ (b j))) :
    ‖(π_ε : L)‖ ^ d / ‖(u_c : K)‖ ≤ pointNorm L x (polyannulusMap (PolyannulusRadii.unit 1) g₀) := by
  have hA_L := isAffinoidAlgebra_polyannulus (K := L) (isValueGroupRadii_unit L 1); have hπ_pos : 0 < ‖(π_ε : L)‖ := norm_pos_iff.mpr π_ε.ne_zero
  let X₁ : Polyannulus L 1 (PolyannulusRadii.unit 1) := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1
  have hfactor (a : L) (ha : a ∈ sL) : ‖(π_ε : L)‖ ≤ pointNorm L x (X₁ - algebraMap L _ a) := by
    obtain ⟨j, hj⟩ := hcov a ha
    have hdiff_lt : pointNorm L x ((X₁ - algebraMap L _ (b j)) - (X₁ - algebraMap L _ a)) < pointNorm L x (X₁ - algebraMap L _ (b j)) := by
      rw [show (X₁ - algebraMap L _ (b j)) - (X₁ - algebraMap L _ a) = algebraMap L _ (a - b j) by rw [sub_sub_sub_cancel_left, ← map_sub], pointNorm_algebraMap]
      exact hj.trans_le (hx j)
    rw [pointNorm_sub_eq_of_lt hA_L x hdiff_lt]; exact hx j
  have hprod_ge : ‖(π_ε : L)‖ ^ d ≤ pointNorm L x (Polynomial.aeval X₁ (P.map (algebraMap K L))) := by
    rw [show Polynomial.aeval X₁ (P.map (algebraMap K L)) = (sL.map fun a ↦ X₁ - algebraMap L _ a).prod by
      rw [hP_L, map_multiset_prod, Multiset.map_map]; congr 1; exact Multiset.map_congr rfl fun a _ ↦ by simp]
    have hpow_le : ∀ t : Multiset L, (∀ a ∈ t, ‖(π_ε : L)‖ ≤ pointNorm L x (X₁ - algebraMap L _ a)) →
        ‖(π_ε : L)‖ ^ Multiset.card t ≤ pointNorm L x ((t.map fun a ↦ X₁ - algebraMap L _ a).prod) := fun t ht ↦ by
      induction t using Multiset.induction_on with
      | empty => simp | @cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, hA_L.pointNorm_mul, Multiset.card_cons, pow_succ']
        exact mul_le_mul (ht a (Multiset.mem_cons_self _ _)) (ih fun c hc ↦ ht c (Multiset.mem_cons_of_mem hc)) (pow_nonneg hπ_pos.le _) (pointNorm_nonneg _)
    simpa [hs_card] using hpow_le sL hfactor
  have hmap_aeval : polyannulusMap (PolyannulusRadii.unit 1) (Polynomial.aeval (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ (1 : ℤ)) (1 : K)) P) =
      Polynomial.aeval X₁ (P.map (algebraMap K L)) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]; congr 1
    · ext c; simp
    · simp [X₁]
  have hlt : pointNorm L x (Polynomial.aeval X₁ (P.map (algebraMap K L)) -
      polyannulusMap (PolyannulusRadii.unit 1) (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀)) <
      pointNorm L x (Polynomial.aeval X₁ (P.map (algebraMap K L))) := by
    have hn : ‖Polynomial.aeval X₁ (P.map (algebraMap K L)) - polyannulusMap (PolyannulusRadii.unit 1)
        (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀)‖ ≤ η := by
      rw [norm_sub_rev, ← hmap_aeval, ← map_sub, norm_polyannulusMap]; exact hg₁_approx
    exact ((hA_L.pointNorm_le_norm x _).trans hn).trans_lt (hη_lt.trans_le hprod_ge)
  exact pointNorm_shift_scale_ge u_c m g₀ x ((pointNorm_sub_eq_of_lt hA_L x hlt).symm ▸ hprod_ge)

/-- Extraction of finite-extension Swiss-cheese centers `b : Fin M → L` (pairwise at distance `1`
on the unit sphere) and radius `π_ε : Lˣ` (`‖π_ε‖ < 1`) such that a nonzero element `g₀` of
`Polyannulus K 1 (unit 1)` is bounded away from zero outside the discs `|X₁ - b_j| < ‖π_ε‖`. -/
theorem exists_swissCheese_centers_and_radius (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (g₀ : Polyannulus K 1 (PolyannulusRadii.unit 1)) (hg₀ : g₀ ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L),
      letI : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L
      letI : IsUltrametricDist L := isUltrametricDist_spectralNorm K L
      letI : CompleteSpace L := completeSpace_spectralNorm K L
      letI : NormedAlgebra K L := spectralNorm.normedAlgebra K L
      ∃ (M : ℕ) (_ : 0 < M) (b : Fin M → L) (π_ε : Lˣ), (∀ j, ‖b j‖ = 1) ∧ (∀ j l, j ≠ l → ‖b j - b l‖ = 1) ∧ 0 < ‖(π_ε : L)‖ ∧ ‖(π_ε : L)‖ < 1 ∧
        let g₀L := polyannulusMap (L := L) (PolyannulusRadii.unit 1) g₀
        let X₁ : Polyannulus L 1 (PolyannulusRadii.unit 1) := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : MaximalSpectrum (Polyannulus L 1 (PolyannulusRadii.unit 1)),
          (∀ j : Fin M, ‖(π_ε : L)‖ ≤ pointNorm L x (X₁ - algebraMap L _ (b j))) → c₀ ≤ pointNorm L x g₀L ∧ pointNorm L x g₀L ≠ 0 := by
  classical
  obtain ⟨u_c, m, d, P, η, hP_monic, hP_deg, hP_0, hP_le, _, hη1, hg₁_approx⟩ := exists_poly_approx_of_polyannulus_ne_zero g₀ hg₀
  obtain ⟨L₀, hF₀, hA₀, hFin₀, hsplit₀, _, _⟩ := exists_finite_field_ext_roots K {P} Fin.elim0 zero_lt_one
  let : NontriviallyNormedField L₀ := spectralNorm.nontriviallyNormedField K L₀; let : IsUltrametricDist L₀ := isUltrametricDist_spectralNorm K L₀
  let : CompleteSpace L₀ := completeSpace_spectralNorm K L₀; let : NormedAlgebra K L₀ := spectralNorm.normedAlgebra K L₀
  have : CharZero L₀ := ⟨fun a b h ↦ Nat.cast_injective (R := K) ((algebraMap K L₀).injective (by simpa using h))⟩
  obtain ⟨s, hs_prod⟩ := splits_iff_exists_multiset.mp (hsplit₀ P (Finset.mem_singleton_self _))
  rw [leadingCoeff_map, hP_monic.leadingCoeff, map_one, Polynomial.C_1, one_mul] at hs_prod
  have hs_card : Multiset.card s = d := by rw [← hP_deg, ← natDegree_map (algebraMap K L₀), hs_prod, natDegree_multiset_prod_X_sub_C_eq_card]
  have hs_norm : ∀ a ∈ s, ‖a‖ = 1 := fun a ha ↦ norm_root_eq_one_of_monic_norm_le_one (hP_monic.map (algebraMap K L₀))
    (by simpa [coeff_map, norm_algebraMap'] using hP_0) (fun k ↦ by simpa [coeff_map, norm_algebraMap'] using hP_le k)
    (by rw [hs_prod, eval_multiset_prod]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C a, Multiset.mem_map.mpr ⟨a, ha, rfl⟩, by simp⟩))
  have hϖ₀_ne : algebraMap K L₀ ϖ ≠ 0 := (_root_.map_ne_zero (algebraMap K L₀)).mpr (norm_ne_zero_iff.mp hϖ0.ne')
  by_cases hd0 : d = 0
  · refine ⟨L₀, hF₀, hA₀, hFin₀, 1, zero_lt_one, fun _ ↦ 1, Units.mk0 (algebraMap K L₀ ϖ) hϖ₀_ne, fun _ ↦ by simp,
      fun j l hjl ↦ absurd (Subsingleton.elim j l) hjl, by simpa [norm_algebraMap'] using hϖ0, by simpa [norm_algebraMap'] using hϖ1,
      ‖(u_c : K)‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr u_c.ne_zero), fun x _ ↦ ?_⟩
    have hA_L := isAffinoidAlgebra_polyannulus (K := L₀) (isValueGroupRadii_unit L₀ 1)
    let g₁L := polyannulusMap (L := L₀) (PolyannulusRadii.unit 1) (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -m) (u_c : K) * g₀)
    have hP1 : P = 1 := by rw [eq_C_of_natDegree_eq_zero (hP_deg.trans hd0), show P.coeff 0 = 1 by simpa [Polynomial.leadingCoeff, hP_deg, hd0] using hP_monic.leadingCoeff, map_one]
    have hn1 : ‖1 - g₁L‖ ≤ η := by rw [hP1, map_one, ← norm_polyannulusMap (L := L₀) (PolyannulusRadii.unit 1), map_sub, map_one] at hg₁_approx; simpa [g₁L, norm_sub_rev] using hg₁_approx
    have hlt : pointNorm L₀ x (1 - g₁L) < pointNorm L₀ x (1 : Polyannulus L₀ 1 _) := by rw [pointNorm_one]; exact ((hA_L.pointNorm_le_norm x _).trans hn1).trans_lt hη1
    have hge := pointNorm_shift_scale_ge u_c m g₀ x (pointNorm_sub_eq_of_lt hA_L x hlt).symm.le
    rw [pointNorm_one, one_div] at hge; exact ⟨hge, ((inv_pos.mpr (norm_pos_iff.mpr u_c.ne_zero)).trans_le hge).ne'⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0; obtain ⟨L_rep, hL_sub, hL_pair, hL_cov⟩ := exists_list_ultrametric_reps s.toFinset
    have hs_ne : s.toFinset.Nonempty := let ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (hs_card ▸ hd_pos); ⟨a, Multiset.mem_toFinset.mpr ha⟩
    have hL_ne : L_rep ≠ [] := fun h ↦ by obtain ⟨a, ha⟩ := hs_ne; obtain ⟨b, hb, _⟩ := hL_cov a ha; simp [h] at hb
    let M := L_rep.length; have hM_pos : 0 < M := List.length_pos_of_ne_nil hL_ne; let b₀ : Fin M → L₀ := L_rep.get
    have hb₀_norm (j : Fin M) : ‖b₀ j‖ = 1 := hs_norm _ (Multiset.mem_toFinset.mp (hL_sub _ (List.get_mem L_rep j)))
    have hb₀_dist {j l : Fin M} (hjl : j ≠ l) : ‖b₀ j - b₀ l‖ = 1 := le_antisymm
      (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hb₀_norm]))
      ((lt_or_gt_of_ne (Fin.val_ne_of_ne hjl)).elim (fun h ↦ List.pairwise_iff_get.mp hL_pair j l h) (fun h ↦ by rw [norm_sub_rev]; exact List.pairwise_iff_get.mp hL_pair l j h))
    have hb₀_cov (a : L₀) (ha : a ∈ s.toFinset) : ∃ j : Fin M, ‖a - b₀ j‖ < 1 :=
      let ⟨b, hb, hlt⟩ := hL_cov a ha; let ⟨k, hk⟩ := List.mem_iff_get.mp hb; ⟨k, (show b₀ k = b from hk).symm ▸ hlt⟩
    choose j_of hj_lt using hb₀_cov
    let η_sep : ℝ := s.toFinset.attach.sup' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ ‖a.1 - b₀ (j_of a.1 a.2)‖
    have hη_sep_lt : η_sep < 1 := (Finset.sup'_lt_iff (Finset.attach_nonempty_iff.mpr hs_ne)).mpr fun a _ ↦ hj_lt a.1 a.2
    have ht_1 : Tendsto (fun n : ℕ ↦ ‖ϖ‖ ^ (1 / (n : ℝ))) atTop (𝓝 1) := by simpa using tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hϖ0.ne')
    obtain ⟨n_ε, hn_pos, hn_sep, hn_eta⟩ := ((eventually_gt_atTop 0).and ((ht_1.eventually (lt_mem_nhds (max_lt hη1 hη_sep_lt))).and
      ((by simpa using ht_1.pow d : Tendsto (fun n : ℕ ↦ (‖ϖ‖ ^ (1 / (n : ℝ))) ^ d) atTop (𝓝 1)).eventually (lt_mem_nhds hη1)))).exists
    obtain ⟨L, hFL, _, _, _, hroots, _⟩ := exists_finite_field_ext_roots L₀ ∅ (fun _ : Fin 1 ↦ Units.mk0 (algebraMap K L₀ ϖ) hϖ₀_ne) hn_pos
    let instAlg : Algebra K L := Algebra.compHom L (algebraMap K L₀); have : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq' rfl
    let instFin : Module.Finite K L := Module.Finite.trans L₀ L; refine ⟨L, hFL, instAlg, instFin, ?_⟩
    dsimp only; let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField K L; let : IsUltrametricDist L := isUltrametricDist_spectralNorm K L
    let : CompleteSpace L := completeSpace_spectralNorm K L; let : NormedAlgebra K L := spectralNorm.normedAlgebra K L; obtain ⟨π_ε, hπ_pow⟩ := hroots 0
    have hnorm_map₀ (y : L₀) : ‖algebraMap L₀ L y‖ = ‖y‖ := by
      rw [show (‖algebraMap L₀ L y‖ : ℝ) = spectralNorm K L (algebraMap L₀ L y) from rfl, show (‖y‖ : ℝ) = spectralNorm K L₀ y from rfl, ← spectralNorm.eq_of_tower]
    have hπ_norm : ‖(π_ε : L)‖ = ‖ϖ‖ ^ (1 / (n_ε : ℝ)) := by
      have hp : ‖(π_ε : L)‖ ^ n_ε = ‖ϖ‖ := by
        rw [← norm_pow, show (π_ε : L) ^ n_ε = algebraMap L₀ L (algebraMap K L₀ ϖ) by simpa using congrArg Units.val hπ_pow, hnorm_map₀, norm_algebraMap']
      rw [one_div, Real.eq_rpow_inv (norm_nonneg _) hϖ0.le (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_natCast, hp]
    have hπ_lt1 : ‖(π_ε : L)‖ < 1 := hπ_norm ▸ Real.rpow_lt_one (norm_nonneg _) hϖ1 (div_pos one_pos (Nat.cast_pos.mpr hn_pos))
    have hπ_pos : 0 < ‖(π_ε : L)‖ := norm_pos_iff.mpr π_ε.ne_zero; let b : Fin M → L := fun j ↦ algebraMap L₀ L (b₀ j)
    refine ⟨M, hM_pos, b, π_ε, fun j ↦ by simpa [b, hnorm_map₀] using hb₀_norm j,
      fun j l hjl ↦ by simpa [b, ← map_sub, hnorm_map₀] using hb₀_dist hjl, hπ_pos, hπ_lt1, ‖(π_ε : L)‖ ^ d / ‖(u_c : K)‖,
      div_pos (pow_pos hπ_pos _) (norm_pos_iff.mpr u_c.ne_zero), fun x hx ↦ ?_⟩
    have hP_L : P.map (algebraMap K L) = ((s.map (algebraMap L₀ L)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [show P.map (algebraMap K L) = (P.map (algebraMap K L₀)).map (algebraMap L₀ L) by simp only [Polynomial.map_map]; congr 1,
        hs_prod, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1; exact Multiset.map_congr rfl fun a _ ↦ by
        change Polynomial.map (algebraMap L₀ L) (X - C a) = X - C (algebraMap L₀ L a)
        rw [Polynomial.map_sub, map_X, map_C]
    have hcov_L : ∀ a ∈ s.map (algebraMap L₀ L), ∃ j : Fin M, ‖a - b j‖ < ‖(π_ε : L)‖ := fun aL haL ↦ by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp haL; let j := j_of a (Multiset.mem_toFinset.mpr ha); refine ⟨j, ?_⟩
      rw [show algebraMap L₀ L a - b j = algebraMap L₀ L (a - b₀ j) by simp [b], hnorm_map₀]
      exact (Finset.le_sup' (fun z : s.toFinset ↦ ‖z.1 - b₀ (j_of z.1 z.2)‖) (Finset.mem_attach _ ⟨a, Multiset.mem_toFinset.mpr ha⟩)).trans_lt (lt_of_le_of_lt (le_max_right _ _) (hπ_norm ▸ hn_sep))
    have hge := swissCheese_poly_lower_bound d hg₁_approx b π_ε (s.map (algebraMap L₀ L)) (by simpa using hs_card) hP_L hcov_L (hπ_norm ▸ hn_eta) x hx
    exact ⟨hge, (div_pos (pow_pos hπ_pos _) (norm_pos_iff.mpr u_c.ne_zero) |>.trans_le hge).ne'⟩

end SwissCheeseCover

section DiscPerturbation

private lemma pointNorm_monomial_sub_eval_le {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (x : MaximalSpectrum (Polyannulus K 1 (PolyannulusRadii.unit 1))) (b : K) (hb : ‖b‖ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hx : pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1 - algebraMap K _ b) ≤ c) (v : Fin 1 → ℤ) :
    pointNorm K x (Polyannulus.monomial (PolyannulusRadii.unit 1) v 1 - algebraMap K _ (evalChar v (fun _ ↦ Units.mk0 b (norm_ne_zero_iff.mp (hb ▸ one_ne_zero)))).val) ≤ c := by
  have hA := isAffinoidAlgebra_polyannulus (K := K) (isValueGroupRadii_unit K 1)
  let X₁ : Polyannulus K 1 (PolyannulusRadii.unit 1) := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero); let bu := Units.mk0 b hb0; have hv_eq : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
  have hpow (k : ℕ) : pointNorm K x (X₁ ^ k - algebraMap K _ (b ^ k)) ≤ c := by
    induction k with
    | zero => simpa using hc | succ k ih =>
      have hsplit : X₁ ^ (k + 1) - algebraMap K _ (b ^ (k + 1)) = X₁ * (X₁ ^ k - algebraMap K _ (b ^ k)) + (X₁ - algebraMap K _ b) * algebraMap K _ (b ^ k) := by simp only [pow_succ', map_mul]; ring
      rw [hsplit]; refine (hA.pointNorm_add_le x _ _).trans (max_le ?_ ?_)
      · rw [hA.pointNorm_mul]; exact (mul_le_mul ((hA.pointNorm_le_norm x _).trans (by dsimp [X₁]; rw [Polyannulus.norm_monomial, norm_one, polyannulusWeight_unit, mul_one])) ih (pointNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [hA.pointNorm_mul, pointNorm_algebraMap, norm_pow, hb, one_pow, mul_one]; exact hx
  rw [show (evalChar v (fun _ ↦ bu)).val = b ^ (v 0) by simp [evalChar, bu]]
  by_cases hn : 0 ≤ v 0
  · lift v 0 to ℕ using hn with k
    rw [zpow_natCast, show Polyannulus.monomial (PolyannulusRadii.unit 1) v 1 = X₁ ^ k by dsimp [X₁]; rw [polyannulus_monomial_pow, one_pow]; congr 1; ext i; simp [hv_eq]]; exact hpow k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, v 0 = -(k : ℤ) := ⟨(-v 0).toNat, by omega⟩
    let inv_fac := -(Polyannulus.monomial (PolyannulusRadii.unit 1) v (b⁻¹ ^ k))
    have hfac : Polyannulus.monomial (PolyannulusRadii.unit 1) v 1 - algebraMap K _ (b ^ v 0) = inv_fac * (X₁ ^ k - algebraMap K _ (b ^ k)) := by
      have hX1k : v + (k • fun _ : Fin 1 ↦ (1 : ℤ)) = 0 := by rw [hv_eq]; ext i; simp [hk]
      have hbk : b⁻¹ ^ k * b ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb0, one_pow]
      dsimp only [inv_fac, X₁]; rw [neg_mul, mul_sub, polyannulus_monomial_pow, one_pow, Polyannulus.algebraMap_eq_monomial,
        Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, Polyannulus.monomial_mul, add_zero, hX1k, hbk, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg, ← hk, neg_sub]
    have hinv : ‖inv_fac‖ ≤ 1 := by rw [norm_neg, Polyannulus.norm_monomial, norm_pow, norm_inv, hb, inv_one, one_pow, polyannulusWeight_unit, mul_one]
    rw [hfac, hA.pointNorm_mul]; exact (mul_le_mul ((hA.pointNorm_le_norm x _).trans hinv) (hpow k) (pointNorm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- A unit-ball Laurent series `h` (`‖h‖ ≤ 1`) whose value at a center `b` (`‖b‖ = 1`) has norm `1`
satisfies `pointNorm K x h = 1` at every point in the disc `pointNorm K x (X₁ - b) ≤ ‖π_ε‖` (`‖π_ε‖ < 1`). -/
theorem polyannulus_unit_ball_perturbation {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (h : Polyannulus K 1 (PolyannulusRadii.unit 1)) (hh : ‖h‖ ≤ 1) (b : K) (hb : ‖b‖ = 1) (π_ε : Kˣ) (hπ : ‖(π_ε : K)‖ < 1)
    (hb_unit : ‖Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ Units.mk0 b (norm_ne_zero_iff.mp (hb ▸ one_ne_zero))) (fun _ ↦ by simp [PolyannulusRadii.unit, hb]) h‖ = 1) :
    let X₁ : Polyannulus K 1 (PolyannulusRadii.unit 1) := Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1
    ∀ x : MaximalSpectrum (Polyannulus K 1 (PolyannulusRadii.unit 1)), pointNorm K x (X₁ - algebraMap K _ b) ≤ ‖(π_ε : K)‖ → pointNorm K x h = 1 := by
  classical
  have hA := isAffinoidAlgebra_polyannulus (K := K) (isValueGroupRadii_unit K 1); let bu : Kˣ := Units.mk0 b (norm_ne_zero_iff.mp (hb ▸ one_ne_zero))
  have hbu : ∀ i : Fin 1, (PolyannulusRadii.unit 1).ρ i ≤ ‖bu.val‖ ∧ ‖bu.val‖ ≤ (PolyannulusRadii.unit 1).R i := fun _ ↦ by simp [PolyannulusRadii.unit, bu, hb]
  let h_b : K := Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu h; have hπ_pos : 0 < ‖(π_ε : K)‖ := norm_pos_iff.mpr π_ε.ne_zero
  have hfin : {v : Fin 1 → ℤ | ‖(π_ε : K)‖ ≤ ‖h.coeff v‖}.Finite := by simpa using h.finite_norm_coeff_mul_weight_ge hπ_pos
  let S : Finset (Fin 1 → ℤ) := hfin.toFinset; let hS : Polyannulus K 1 (PolyannulusRadii.unit 1) := ∑ v ∈ S, Polyannulus.monomial (PolyannulusRadii.unit 1) v (h.coeff v)
  have hhS_norm : ‖h - hS‖ ≤ ‖(π_ε : K)‖ := Polyannulus.norm_le_iff.mpr fun v ↦ by
    rw [polyannulusWeight_unit, mul_one, Polyannulus.sub_coeff, polyannulus_finset_sum_coeff]; by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v (fun w _ hwm ↦ by simp [Polyannulus.monomial_coeff, hwm.symm]) (fun hm ↦ absurd hv hm)]; simp [hπ_pos.le]
    · rw [Finset.sum_eq_zero fun w hw ↦ by simp [Polyannulus.monomial_coeff, show v ≠ w from fun heq ↦ hv (heq ▸ hw)], sub_zero]; exact le_of_not_ge fun hge ↦ hv (hfin.mem_toFinset.mpr hge)
  dsimp only; intro x hx
  have hS_pt : pointNorm K x (hS - algebraMap K _ (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu hS)) ≤ ‖(π_ε : K)‖ := by
    have hsum_eq : hS - algebraMap K _ (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu hS) =
        ∑ v ∈ S, algebraMap K _ (h.coeff v) * (Polyannulus.monomial (PolyannulusRadii.unit 1) v 1 - algebraMap K _ (evalChar v (fun _ ↦ bu)).val) := by
      simp only [hS, map_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Polyannulus.eval_monomial]; simp only [Algebra.algebraMap_self, RingHom.id_apply, Polyannulus.algebraMap_eq_monomial, mul_sub, Polyannulus.monomial_mul, zero_add, mul_one]
    rw [hsum_eq]; induction S using Finset.induction_on with
    | empty => simp [hπ_pos.le]
    | insert v t hv ih =>
      rw [Finset.sum_insert hv]; refine (hA.pointNorm_add_le x _ _).trans (max_le ?_ ih); rw [hA.pointNorm_mul, pointNorm_algebraMap]
      have hc_le : ‖h.coeff v‖ ≤ ‖h‖ := by simpa using Polyannulus.norm_coeff_mul_weight_le h v
      exact (mul_le_mul (hc_le.trans hh) (pointNorm_monomial_sub_eval_le x b hb hπ_pos.le hx v) (pointNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdiff_lt : pointNorm K x (algebraMap K _ h_b - h) < pointNorm K x (algebraMap K _ h_b) := by
    have hsplit : algebraMap K _ h_b - h = algebraMap K _ (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu (h - hS)) -
        (hS - algebraMap K _ (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu hS)) - (h - hS) := by simp only [h_b, map_sub]; ring
    have hev : pointNorm K x (algebraMap K _ (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ bu) hbu (h - hS))) ≤ ‖(π_ε : K)‖ := by rw [pointNorm_algebraMap]; exact (Polyannulus.norm_eval_le _ _ _ _).trans hhS_norm
    rw [hsplit, pointNorm_algebraMap, show ‖h_b‖ = 1 from hb_unit]
    exact ((pointNorm_sub_le' hA x _ _).trans (max_le ((pointNorm_sub_le' hA x _ _).trans (max_le hev hS_pt)) ((hA.pointNorm_le_norm x _).trans hhS_norm))).trans_lt hπ
  rw [pointNorm_sub_eq_of_lt hA x hdiff_lt, pointNorm_algebraMap, show ‖h_b‖ = 1 from hb_unit]
end DiscPerturbation
end Lib.AlgebraicGeometry.Degeneration
